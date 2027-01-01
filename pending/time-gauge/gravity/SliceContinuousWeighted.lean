import SliceContinuousWeightedProduct

/-! # Stability of the meter variance under multiplication and squaring -/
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

theorem variance_norm_le (f : C(Ω,ℝ)) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ x : E, (⟪x,D.defect f f x⟫_ℂ).re ≤ R * ‖x‖^2) :
    ‖D.defect f f‖ ≤ R := by
  have he := D.defect_norm_of_bounds f f hr hr h h
  rw [← sq] at he
  exact (sq_le_sq₀ (norm_nonneg _) hr).mp he

theorem defect_product (f g : C(Ω,ℝ)) :
    ‖D.defect (f*g) (f*g)‖ ≤
      2 * (‖f‖^2 * ‖D.defect g g‖ + ‖g‖^2 * ‖D.defect f f‖) :=
  D.variance_norm_le _ (by positivity) (D.product_inner f g)

theorem defect_square (f : C(Ω,ℝ)) :
    ‖D.defect (f*f) (f*f)‖ ≤ 4 * ‖f‖^2 * ‖D.defect f f‖ :=
  (D.defect_product f f).trans_eq (by ring)

/-- A uniformly positive weight also gives a lower bound on the operator norm. -/
theorem weighted_floor (f h : C(Ω,ℝ)) {r : ℝ} (hr : 0 < r) (hh : ∀ w, r ≤ h w) :
    r * ‖D.defect f f‖ ≤ ‖D.weighted f h‖ := by
  rw [mul_comm r,← le_div_iff₀ hr]
  apply D.variance_norm_le _ (div_nonneg (norm_nonneg _) hr.le)
  intro x
  have hw (w : Ω) : (r • (1 : C(Ω,ℝ))) w ≤ h w := by
    change r * 1 ≤ h w
    simpa only [mul_one] using hh w
  have hp := D.weighted_mono f hw x
  rw [weighted_smul,weighted_one,ContinuousLinearMap.smul_apply,inner_smul_right_eq_smul,
    Complex.smul_re,smul_eq_mul] at hp
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm _ r]
  refine hp.trans ((re_inner_le_norm (𝕜:=ℂ) _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left ((D.weighted f h).le_opNorm x) (norm_nonneg x)).trans_eq
    (by ring)

#print axioms defect_product
#print axioms defect_square
#print axioms weighted_floor
end Readout
end ADM.Slice.ContinuousMeter
