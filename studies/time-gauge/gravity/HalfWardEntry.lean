import HalfTensor
import DustGeometry
import TensorWard
import DensityCovADMBase

/-! # Tensor labels in the span of ADM half-lapse defects -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1200000

variable (u : Interaction) (Λ : ℝ)
  {W : Submodule ℂ Wave} (hm : ∀ f k h, defect u Λ f k h ∈ W)

/-- The two coordinate probes recover arbitrary scalar smearings. -/
private theorem recover (P : R → Prop) (ha : ∀ a b, P a → P b → P (a+b)) (i : I)
    (hd : ∀ f d : R, (∀ r, chart.d r f = if r = i then d else 0) → ∀ h, P (h*d))
    (h : R) : P h := by
  have e : (h * -sn i) * -sn i + (h * cs i) * cs i = h := by
    apply eval_ext
    intro x
    have he := congrArg (eval x) (circle i)
    rw [map_add,map_pow,map_pow,map_one] at he
    simp only [map_add,map_mul,map_neg]
    linear_combination eval x h * he
  rw [← e]
  exact ha _ _ (hd (cs i) (-sn i) (fun r => d_cs r i) _) (hd (sn i) (cs i) (fun r => d_sn r i) _)

include hm in
theorem second_mem (f k h : R) : second u Λ f k h ∈ W :=
  W.sub_mem (W.sub_mem (hm _ _ _) (hm _ _ _)) (hm _ _ _)

include hm in
theorem entry_mem (i j : I) (h : R) : entry u Λ i j h ∈ W := by
  apply recover (fun f => entry u Λ i j f ∈ W) _ j _ h
  · intro a b ha hb
    rw [entry_add]
    exact W.add_mem ha hb
  · intro f a hf g
    apply recover (fun x => entry u Λ i j (x*a) ∈ W) _ i _ g
    · intro x y hx hy
      rw [add_mul,entry_add]
      exact W.add_mem hx hy
    · intro k b hk y
      rw [mul_assoc,← axis_entry u Λ i j y hf hk]
      exact second_mem u Λ hm f k y

private theorem inverse_transport (X : Vec R) (i j : I) :
    Transport X (metric.b i j)
      (∑ k, (region.constant (chart.d k (X i)) * metric.b k j +
        metric.b i k * region.constant (chart.d k (X j)))) := by
  intro z
  rw [read_b,Dust.velocity_b,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
  change chart.dir X ((g z).b i j) = region.read z _ + (-(g z).shiftT X) i j
  rw [(g z).inv_rate]
  simp only [up,flow,act,Pi.sub_apply,Pi.add_apply,transpose,jac,map_sum,map_add,map_mul,
    Region.read_const,read_b,Finset.sum_add_distrib]
  abel

theorem smear_transport (X : Vec R) (i j : I) (h : R) :
    Transport X (smear i j h)
      (smear i j (rate (3/2) X h) +
        ∑ k, (smear k j (h * chart.d k (X i)) + smear i k (h * chart.d k (X j)))) := by
  have hw : DensityFactor (metric.w * factor) (3/2) := by
    convert reciprocal_density.mul factor_density using 1
    norm_num
  have ht := (hw.transport X h).mul (inverse_transport X i j)
  convert ht using 1
  simp only [smear,map_mul,Finset.mul_sum,mul_add]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem local_seed (a : L) : localH u Λ a seed = atom (a * energyDensity u Λ) := by
  have he : localK a seed = 0 := by
    apply Subtype.ext
    funext z
    rw [localK_at,gravK_seed]
  rw [localH_base,LinearMap.add_apply,he,zero_add,mult_seed]

theorem D_entry (X : Vec R) (i j : I) (h : R) :
    D X (entry u Λ i j h) = Complex.I •
      (entry u Λ i j (rate (3/2) X h) +
        ∑ k, (entry u Λ k j (h * chart.d k (X i)) + entry u Λ i k (h * chart.d k (X j)))) := by
  have e := LinearMap.congr_fun (local_DH u Λ (smear_transport X i j h)) seed
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,LinearMap.smul_apply,
    D_seed,map_zero,sub_zero,local_seed,local_seed] at e
  have ha (a : L) : atom a = atomLinear a := rfl
  simpa only [entry,ha,add_mul,Finset.sum_mul,map_add,map_sum] using e

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (J : Wave →ₗ[ℂ] E)
  (hd : ∀ X, DensityCov.SymmetricOn W J (D X))

include hm hd in
theorem entry_null (i j : I) (h : R) : J (entry u Λ i j h) = 0 :=
  TensorWard.vanish (3/2) (entry u Λ) D J (entry_add u Λ)
    (fun a b c f => entry_smul u Λ a b f c) (entry_symm u Λ)
    (fun X a b f m n g => hd X (entry_mem u Λ hm a b f) (entry_mem u Λ hm m n g))
    (D_entry u Λ) i j h

include hm hd in
theorem second_null (f k h : R) : J (second u Λ f k h) = 0 := by
  rw [second_entries]
  simp only [map_sum,entry_null u Λ hm J hd,Finset.sum_const_zero]

#print axioms entry_mem
#print axioms smear_transport
#print axioms D_entry
#print axioms entry_null
#print axioms second_null
end ADM.Quantum.Half
