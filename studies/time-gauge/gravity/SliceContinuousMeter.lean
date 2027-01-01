import SliceContinuousMeterBound

/-! # A quantitative multiplicative domain for a positive continuous readout -/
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

/-- Quantitative loss of multiplicativity when f has small meter variance.
The estimate is in operator norm, independently of the Hilbert-space dimension. -/
theorem defect_bound (f g : C(Ω,ℝ)) :
    ‖D.defect f g‖^2 ≤ ‖g‖^2 * ‖D.defect f f‖ := by
  let C := ‖g‖^2 * ‖D.defect f f‖
  have hc : 0 ≤ C := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  suffices h : ‖D.defect f g‖ ≤ Real.sqrt C from
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h |>.trans_eq (Real.sq_sqrt hc)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro y
  let x := D.defect f g y
  by_cases hx : x = 0
  · change ‖x‖ ≤ _
    rw [hx,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hs : (⟪x,D.defect f f x⟫_ℂ).re ≤ ‖x‖^2 * ‖D.defect f f‖ := by
    refine (re_inner_le_norm (𝕜:=ℂ) _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((D.defect f f).le_opNorm x)
      (norm_nonneg x)).trans_eq ?_
    ring
  have h : (‖x‖^2)^2 ≤ ‖g‖^2 * (‖x‖^2 * ‖D.defect f f‖) * ‖y‖^2 := by
    have he : (⟪x,D.defect f g y⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) x
    have hh := D.defect_inner f g x y
    rw [he] at hh
    exact hh.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) (sq_nonneg _))
  change ‖x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hc]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  unfold C
  linarith only [h]

/-- Saturation of Kadison's inequality for one reading suffices. -/
theorem multiplicative {f : C(Ω,ℝ)} (hf : D.avg (f*f) = D.avg f * D.avg f)
    (g : C(Ω,ℝ)) : D.avg (f*g) = D.avg f * D.avg g := by
  have hz : D.defect f f = 0 := sub_eq_zero.mpr hf
  have h := D.defect_bound f g
  rw [hz,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

theorem multiplicative_right {f : C(Ω,ℝ)} (hf : D.avg (f*f) = D.avg f * D.avg f)
    (g : C(Ω,ℝ)) : D.avg (g*f) = D.avg g * D.avg f := by
  have h := congrArg star (D.multiplicative hf g)
  rw [star_mul,(D.self _).star_eq,(D.self g).star_eq,(D.self f).star_eq,mul_comm f g] at h
  exact h

theorem commute {f : C(Ω,ℝ)} (hf : D.avg (f*f) = D.avg f * D.avg f)
    (g : C(Ω,ℝ)) : Commute (D.avg f) (D.avg g) := by
  exact ((D.multiplicative hf g).symm.trans (congrArg D.avg (mul_comm f g))).trans
    (D.multiplicative_right hf g)

#print axioms defect_bound
#print axioms multiplicative
#print axioms multiplicative_right
#print axioms commute
end Readout
end ADM.Slice.ContinuousMeter
