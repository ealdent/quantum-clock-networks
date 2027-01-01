import SliceWeylRangePath

/-! # Toeplitz–Hausdorff for a pair of complex linear maps on a common domain -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open Set
open scoped InnerProductSpace ComplexConjugate
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

open RangePath (Q)

private theorem normal_witness (A B : E →ₗ[ℂ] F) {v : E} {z d : ℂ}
    (hd : d ≠ 0) (hv : v ≠ 0) (hq : Q A B z d v v = 0) :
    ∃ u : E, ‖u‖ = 1 ∧ ⟪A u,B u⟫_ℂ = z := by
  let u := (‖v‖:ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have he : Q A B z d u u = 0 := by unfold u; rw [RangePath.scale,hq,mul_zero]
  unfold Q at he
  rw [inner_self_eq_norm_sq_to_K,hu] at he
  refine ⟨u,hu,?_⟩
  simpa [sub_eq_zero] using (div_eq_zero_iff.mp he).resolve_right hd

/-- No boundedness, completeness, or self-adjointness hypotheses are needed. -/
theorem range_convex (A B : E →ₗ[ℂ] F) :
    Convex ℝ {z : ℂ | ∃ v : E, ‖v‖ = 1 ∧ ⟪A v,B v⟫_ℂ = z} := by
  intro p hp q hq a b ha hb hab
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,hq⟩ := hq
  by_cases he : p = q
  · rw [he,← add_smul,hab,one_smul]
    exact ⟨y,hy,hq⟩
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha,zero_add] at hab
    rw [← ha,hab,zero_smul,one_smul,zero_add]
    exact ⟨y,hy,hq⟩
  rcases hb.eq_or_lt with hb|hb
  · rw [← hb,add_zero] at hab
    rw [← hb,hab,zero_smul,one_smul,add_zero]
    exact ⟨x,hx,hp⟩
  let z := a • p + b • q
  have hd : p-q ≠ 0 := sub_ne_zero.mpr he
  have hs : (a:ℂ) + (b:ℂ) = 1 := by exact_mod_cast hab
  have h₁ : Q A B z (p-q) x x = (b:ℂ) := by
    unfold Q z
    rw [hp,inner_self_eq_norm_sq_to_K,hx,Complex.real_smul,Complex.real_smul,div_eq_iff hd]
    simp only [map_one,one_pow,mul_one]
    linear_combination -p * hs
  have h₂ : Q A B z (p-q) y y = -(a:ℂ) := by
    unfold Q z
    rw [hq,inner_self_eq_norm_sq_to_K,hy,Complex.real_smul,Complex.real_smul,div_eq_iff hd]
    simp only [map_one,one_pow,mul_one]
    linear_combination -q * hs
  obtain ⟨v,hv,hv'⟩ := RangePath.zero A B z (p-q) ha hb h₁ h₂
  exact normal_witness A B hd hv hv'

/-- The witness stays inside any prescribed complex subspace, closed or not. -/
theorem range_convex_on (A B : E →ₗ[ℂ] F) (S : Submodule ℂ E) :
    Convex ℝ {z : ℂ | ∃ v ∈ S, ‖v‖ = 1 ∧ ⟪A v,B v⟫_ℂ = z} := by
  convert range_convex (A.comp S.subtype) (B.comp S.subtype) using 1
  ext z
  constructor
  · rintro ⟨v,hv,hu,he⟩
    exact ⟨⟨v,hv⟩,hu,he⟩
  · rintro ⟨v,hu,he⟩
    exact ⟨v.val,v.property,hu,he⟩

#print axioms range_convex
#print axioms range_convex_on
end ADM.Slice.Tidal.Fock.Thermal
