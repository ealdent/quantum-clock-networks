import SliceContinuousWeightedPair

/-! # Cauchy–Schwarz for operator covariance in its actual product order -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

namespace Readout
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

/-- No commutation is assumed. -/
theorem defect_cauchy_inner (f g : C(Ω,ℝ)) (x y : E) :
    (⟪x,D.defect f g y⟫_ℂ).re^2 ≤
      (⟪x,D.defect f f x⟫_ℂ).re * (⟪y,D.defect g g y⟫_ℂ).re := by
  have hx : D.form f x (D.avg f x) = D.form 1 (D.avg f x) (D.avg f x) := by
    rw [form_symm,form,form,D.one,ContinuousLinearMap.one_apply]
  have hy : D.form g y (D.avg g y) = D.form 1 (D.avg g y) (D.avg g y) := by
    rw [form_symm,form,form,D.one,ContinuousLinearMap.one_apply]
  have hfx : D.form f x (D.avg g y) = D.form 1 (D.avg f x) (D.avg g y) := by
    rw [form,form,D.one,ContinuousLinearMap.one_apply]
    exact congrArg Complex.re (show ⟪x,D.avg f (D.avg g y)⟫_ℂ =
      ⟪D.avg f x,D.avg g y⟫_ℂ from ((D.self f).isSymmetric _ _).symm)
  have he (t : ℝ) : 0 ≤ (⟪x,D.defect f f x⟫_ℂ).re * (t*t) +
      (2*(⟪x,D.defect f g y⟫_ℂ).re)*t + (⟪y,D.defect g g y⟫_ℂ).re := by
    refine (D.pairVariance_nonneg f g 1 (fun _ => zero_le_one) (t • x) y
      (t • D.avg f x + D.avg g y)).trans_eq ?_
    rw [defect_diag,defect_diag D g,defect_form,mul_comm f g]
    simp only [pairVariance,variance,one_mul,form_add_left,form_add_right,form_smul_left,
      form_smul_right,hx,hy,hfx,D.form_symm 1 (D.avg g y) (D.avg f x),
      D.form_symm g y (D.avg f x)]
    ring
  have h := discrim_le_zero he
  rw [discrim] at h
  linarith only [h]

theorem defect_norm_of_bounds (f g : C(Ω,ℝ)) {R S : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hf : ∀ x : E, (⟪x,D.defect f f x⟫_ℂ).re ≤ R * ‖x‖^2)
    (hg : ∀ y : E, (⟪y,D.defect g g y⟫_ℂ).re ≤ S * ‖y‖^2) :
    ‖D.defect f g‖^2 ≤ R*S := by
  suffices h : ‖D.defect f g‖ ≤ Real.sqrt (R*S) from
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h |>.trans_eq
      (Real.sq_sqrt (mul_nonneg hr hs))
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro y
  let x := D.defect f g y
  by_cases hx : x = 0
  · change ‖x‖ ≤ _
    rw [hx,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hp : 0 ≤ (⟪y,D.defect g g y⟫_ℂ).re := by
    rw [defect_diag]
    exact D.variance_nonneg _ _ (fun _ => zero_le_one) _ _
  have h := (D.defect_cauchy_inner f g x y).trans
    (mul_le_mul (hf x) (hg y) hp (mul_nonneg hr (sq_nonneg _)))
  rw [show (⟪x,D.defect f g y⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) x] at h
  change ‖x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hr hs)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  linarith only [h]

theorem defect_le (f : C(Ω,ℝ)) (x : E) :
    (⟪x,D.defect f f x⟫_ℂ).re ≤ ‖D.defect f f‖ * ‖x‖^2 := by
  refine (re_inner_le_norm (𝕜:=ℂ) _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((D.defect f f).le_opNorm x) (norm_nonneg x)).trans_eq
    (by ring)

/-- The product bound uses the true variance of each factor. -/
theorem defect_cauchy (f g : C(Ω,ℝ)) :
    ‖D.defect f g‖^2 ≤ ‖D.defect f f‖ * ‖D.defect g g‖ :=
  D.defect_norm_of_bounds f g (norm_nonneg _) (norm_nonneg _) (D.defect_le f) (D.defect_le g)

#print axioms defect_cauchy_inner
#print axioms defect_cauchy
end Readout
end ADM.Slice.ContinuousMeter
