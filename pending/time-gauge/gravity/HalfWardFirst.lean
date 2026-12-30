import HalfWardCurrent

/-!
# Spatial covariance of the first response in the quotient

The exact mixed bracket acts on each of the three lapse insertions.
After the second responses vanish, the product identity in the first
slot changes the transport weight in the last slot from 1/2 to 3/2.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1200000

variable (u : Interaction) (Λ : ℝ)

theorem first_add_left (f g h : R) :
    first u Λ (f+g) h = first u Λ f h + first u Λ g h := by
  simp only [first,defect,LinearMap.sub_apply,Module.End.mul_apply,halfH_add,
    LinearMap.add_apply,map_add]
  abel

theorem first_add_right (f g h : R) :
    first u Λ f (g+h) = first u Λ f g + first u Λ f h := by
  simp only [first,defect,halfH_add,LinearMap.add_apply,map_add]

theorem first_neg_left (f h : R) :
    first u Λ (-f) h = -first u Λ f h := by
  have e : halfH u Λ (-f) = -halfH u Λ f := map_neg (weightedH u Λ factor) f
  simp only [first,defect,LinearMap.sub_apply,Module.End.mul_apply,e,LinearMap.neg_apply,map_neg]
  abel

theorem first_neg_right (f h : R) :
    first u Λ f (-h) = -first u Λ f h := by
  have e : halfH u Λ (-h) = -halfH u Λ h := map_neg (weightedH u Λ factor) h
  simp only [first,defect,e,LinearMap.neg_apply,map_neg]

private theorem real_scale (r : ℝ) (p : Wave) : r • p = (r : ℂ) • p := by
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,Complex.real_smul,smul_eq_mul]

theorem first_smul_right (f h : R) (r : ℝ) :
    first u Λ f (r • h) = (r : ℂ) • first u Λ f h := by
  simp only [first,defect,halfH_smul,LinearMap.smul_apply,real_scale,map_smul]

theorem current_add (i : I) (f g : R) :
    current u Λ i (f+g) = current u Λ i f + current u Λ i g := by
  simp only [current,mul_add,first_add_right]
  abel

theorem current_smul (i : I) (r : ℝ) (f : R) :
    current u Λ i (r • f) = (r : ℂ) • current u Λ i f := by
  simp only [current,mul_smul_comm,first_smul_right,smul_sub]

private theorem D_halfH (X : Vec R) (f : R) (p : Wave) :
    D X (halfH u Λ f p) =
      Complex.I • halfH u Λ (HalfFock.transport X f) p + halfH u Λ f (D X p) := by
  have he := LinearMap.congr_fun (half_DH u Λ f X) p
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,LinearMap.smul_apply] at he
  exact sub_eq_iff_eq_add.mp he

theorem D_defect (X : Vec R) (a b h : R) :
    D X (defect u Λ a b h) = Complex.I •
      (defect u Λ (HalfFock.transport X a) b h +
       defect u Λ a (HalfFock.transport X b) h +
       defect u Λ a b (HalfFock.transport X h)) := by
  simp only [defect,LinearMap.sub_apply,Module.End.mul_apply,map_sub,D_halfH,
    D_seed,map_zero,map_add,map_smul,smul_add,smul_sub]
  abel

variable {W : Submodule ℂ Wave} (hm : ∀ f k h, defect u Λ f k h ∈ W)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Wave →ₗ[ℂ] E)
  (hd : ∀ X, DensityCov.SymmetricOn W J (D X))

include hm hd in
theorem first_product_mod (f k h : R) :
    J (first u Λ (f*k) h) = J (first u Λ f (k*h)) + J (first u Λ k (f*h)) := by
  have e := second_null u Λ hm J hd f k h
  rw [second,map_sub,map_sub] at e
  exact sub_eq_zero.mp (by rw [← sub_sub]; exact e)

include hm hd in
theorem first_current_mod (f h : R) :
    J (first u Λ f h) = ∑ i, J (current u Λ i (h * chart.d i f)) := by
  rw [first_expansion]
  simp only [map_sum,map_add,map_smul,entry_null u Λ hm J hd,Finset.sum_const_zero,
    smul_zero,add_zero]

include hm hd in
theorem D_first_mod (X : Vec R) (f h : R) :
    J (D X (first u Λ f h)) = Complex.I •
      (J (first u Λ (chart.dir X f) h) + J (first u Λ f (rate (3/2) X h))) := by
  let a := (1/2:ℝ) • chart.div X
  have e (k : R) : HalfFock.transport X k = chart.dir X k + a*k := by
    simp only [HalfFock.transport,a,smul_mul_assoc]
  have e1 : HalfFock.transport X 1 = a := by rw [e,dir_one,zero_add,mul_one]
  have e3 : rate (3/2) X h = chart.dir X h + (a*h+a*h+a*h) := by
    apply eval_ext
    intro x
    simp only [rate,a,map_add,map_mul,map_smul,smul_eq_mul]
    ring
  change J (D X (defect u Λ 1 f h)) = _
  rw [D_defect,e1,defect_first,← first,← first,e,e,e3]
  simp only [first_add_left,first_add_right,map_add,map_smul,map_sub,
    first_product_mod u Λ hm J hd]
  congr 1
  abel

#print axioms current_add
#print axioms current_smul
#print axioms D_defect
#print axioms first_product_mod
#print axioms first_current_mod
#print axioms D_first_mod
end ADM.Quantum.Half
