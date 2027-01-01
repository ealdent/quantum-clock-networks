import HalfWardFirst
import VectorWard

/-!
# Spatial symmetry alone kills the half-lapse defect

The domain W can be the span of the three-normal defects. No symmetry
of a normal generator or invariance under normal generators is used.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1200000

variable (u : Interaction) (Λ : ℝ)
  {W : Submodule ℂ Wave} (hm : ∀ f k h, defect u Λ f k h ∈ W)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Wave →ₗ[ℂ] E)
  (hd : ∀ X, DensityCov.SymmetricOn W J (D X))

private theorem rate_mul (X : Vec R) (a h : R) :
    rate (3/2) X (a*h) = a * rate (3/2) X h + (chart.dir X a)*h := by
  apply eval_ext
  intro x
  simp only [rate,Electric.Chart.dir_mul,map_add,map_mul,map_smul,smul_eq_mul]
  ring

include hm hd in
private theorem D_current_first (X : Vec R) (i : I) (h : R) :
    J (D X (current u Λ i h)) = Complex.I •
      (J (current u Λ i (rate (3/2) X h)) + J (first u Λ (X i) h)) := by
  have e : cs i * (cs i * h) + sn i * (sn i * h) = h := by
    rw [← mul_assoc,← mul_assoc,← add_mul,← sq,← sq,add_comm, circle,one_mul]
  have he : J (first u Λ (X i) h) =
      J (first u Λ (X i) (cs i * (cs i * h))) +
      J (first u Λ (X i) (sn i * (sn i * h))) := by
    rw [← map_add,← first_add_right,e]
  rw [current,map_sub,map_sub,D_first_mod u Λ hm J hd,D_first_mod u Λ hm J hd,
    ← smul_sub,rate_mul,rate_mul,dir_sn,dir_cs,first_neg_left,map_neg,
    show -(X i * sn i) * h = -(X i * sn i * h) by ring,
    first_product_mod u Λ hm J hd,first_product_mod u Λ hm J hd,he]
  simp only [current,first_add_right,first_neg_right,map_add,map_neg,map_sub,mul_assoc]
  congr 1
  abel

include hm hd in
theorem D_current_mod (X : Vec R) (i : I) (h : R) :
    J (D X (current u Λ i h)) = Complex.I • J
      (current u Λ i (rate (3/2) X h) +
        ∑ k, current u Λ k (h * chart.d k (X i))) := by
  rw [D_current_first u Λ hm J hd,first_current_mod u Λ hm J hd,map_add,map_sum]

include hm hd in
theorem current_null (i : I) (h : R) : J (current u Λ i h) = 0 :=
  VectorWard.vanish_mod (3/2) (current u Λ) D J (current_add u Λ) (current_smul u Λ)
    (fun X a f b k => hd X (current_mem u Λ hm a f) (current_mem u Λ hm b k))
    (D_current_mod u Λ hm J hd) i h

include hm hd in
theorem first_null (f h : R) : J (first u Λ f h) = 0 := by
  rw [first_current_mod u Λ hm J hd]
  simp only [current_null u Λ hm J hd,Finset.sum_const_zero]

include hm hd in
/-- Any spatially symmetric realization on a subspace containing these
defects annihilates all of them. -/
theorem defect_null (f k h : R) : J (defect u Λ f k h) = 0 := by
  rw [defect_first,map_sub,first_null u Λ hm J hd,first_null u Λ hm J hd,sub_zero]

#print axioms D_current_mod
#print axioms current_null
#print axioms first_null
#print axioms defect_null
end ADM.Quantum.Half
