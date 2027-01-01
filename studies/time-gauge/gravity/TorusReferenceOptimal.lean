import TorusReferenceDistance

/-! # An explicit attaining pure-state effect -/
noncomputable section
namespace ADM.Quantum.Reference
open scoped InnerProductSpace ComplexConjugate
open Set
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {J : X ≃ₗᵢ[ℝ] X} {F : X →L[ℂ] X} {p : ℝ}
set_option maxHeartbeats 640000

variable {x y : X}

def projector (x : X) : X →L[ℂ] X := (innerSL ℂ x).smulRight x

theorem projector_apply (x v : X) : projector x v = ⟪x,v⟫_ℂ • x := rfl

theorem projector_born (x v : X) : born v (projector x) = ‖⟪x,v⟫_ℂ‖^2 := by
  rw [born,projector_apply,inner_smul_right,← inner_conj_symm v x,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]

theorem projector_sa [CompleteSpace X] (x : X) : IsSelfAdjoint (projector x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪projector x v,w⟫_ℂ = ⟪v,projector x w⟫_ℂ
  rw [projector_apply,projector_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem projector_effect [CompleteSpace X] (hx : ‖x‖ = 1) : Effect (projector x) := by
  refine ⟨projector_sa x,fun v => ?_⟩
  rw [projector_born]
  refine ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) ?_ _⟩
  simpa only [hx,one_mul] using norm_inner_le_norm (𝕜:=ℂ) x v

theorem projector_contrast [CompleteSpace X] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : X) :
    |born v (projector x) - born v (projector y)| ≤ separation x y * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv,born]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ((‖v‖⁻¹ : ℝ):ℂ) • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv'),inv_mul_cancel₀ hv'.ne']
  have hh := (projector_effect hw).contrast_abs hx hy
  have he (u : X) : born u (projector w) = (‖v‖^2)⁻¹ * born v (projector u) := by
    rw [projector_born,norm_inner_symm,projector_born]
    simp only [w,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      mul_pow,sq_abs,inv_pow]
  rw [he,he,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (‖v‖^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < ‖v‖^2),mul_comm (‖v‖^2)] at hh
  exact hh

/-- The inverse is zero on coincident rays, giving the fair coin there. -/
def optimal (x y : X) : X →L[ℂ] X :=
  ((1/2:ℝ):ℂ) • (1 + (((separation x y)⁻¹ : ℝ):ℂ) • (projector x - projector y))

theorem optimal_born (x y v : X) :
    born v (optimal x y) = (‖v‖^2 +
      (separation x y)⁻¹ * (born v (projector x) - born v (projector y)))/2 := by
  rw [born,optimal,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_right,inner_add_right,inner_smul_right,inner_sub_right]
  have hh : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hh,born]
  ring

theorem optimal_sa [CompleteSpace X] (x y : X) : IsSelfAdjoint (optimal x y) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪optimal x y v,w⟫_ℂ = ⟪v,optimal x y w⟫_ℂ
  have he (z : X) : ⟪projector z v,w⟫_ℂ = ⟪v,projector z w⟫_ℂ :=
    (projector_sa z).isSymmetric _ _
  simp only [optimal,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.sub_apply,
    inner_smul_left,inner_add_left,inner_sub_left,inner_smul_right,inner_add_right,
    inner_sub_right,he,Complex.conj_ofReal]

theorem optimal_effect [CompleteSpace X] (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Effect (optimal x y) := by
  refine ⟨optimal_sa _ _,fun v => ?_⟩
  rw [optimal_born]
  have hh : |(separation x y)⁻¹ * (born v (projector x) - born v (projector y))| ≤ ‖v‖^2 := by
    rcases (show 0 ≤ separation x y from Real.sqrt_nonneg _).eq_or_lt with hs|hs
    · rw [← hs,inv_zero,zero_mul,abs_zero]
      exact sq_nonneg _
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
    exact projector_contrast hx hy v
  exact ⟨by linarith only [(abs_le.mp hh).1],by linarith only [(abs_le.mp hh).2]⟩

#print axioms projector_effect
#print axioms projector_contrast
#print axioms optimal_born
#print axioms optimal_sa
#print axioms optimal_effect
end ADM.Quantum.Reference
