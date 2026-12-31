import SliceBranchSharpBase

/-! # Gap estimates for exact yes/no readout on arbitrary vectors -/
noncomputable section
namespace ADM.Slice.Branch.Sharp
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K : E →L[ℂ] E} {r : ℝ}

private theorem diagonal {P : E →L[ℂ] E} (hp : IsStarProjection P) (x : E) :
    ⟪P x,x⟫_ℂ = (‖P x‖:ℂ)^2 := by
  have h : P (P x) = P x := DFunLike.congr_fun (show P*P = P from hp.isIdempotentElem) x
  calc
    _ = ⟪P (P x),x⟫_ℂ := by rw [h]
    _ = ⟪P x,P x⟫_ℂ := hp.isSelfAdjoint.isSymmetric (P x) x
    _ = _ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

private theorem bound {P : E →L[ℂ] E} (hp : IsStarProjection P) (x : E)
    (h : 3/8 * ‖P x‖^2 ≤ |(⟪P x,K x⟫_ℂ).re - r * ‖P x‖^2|) :
    ‖P x‖ ≤ 8/3 * ‖K x - (r:ℂ) • x‖ := by
  have hc : |(⟪P x,K x - (r:ℂ) • x⟫_ℂ).re| ≤ ‖P x‖ * ‖K x - (r:ℂ) • x‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [inner_sub_right,inner_smul_right,diagonal hp,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at hc
  by_cases hz : ‖P x‖ = 0
  · rw [hz]
    positivity
  apply le_of_mul_le_mul_left _ ((norm_nonneg (P x)).lt_of_ne (Ne.symm hz))
  linarith only [h.trans hc]

/-- The nonnegative projection fixes a positive approximate eigenvector up
to its residual divided by the guaranteed gap. No normalization is needed. -/
theorem accept (hk : IsSelfAdjoint K) (x : E) (hr : 3/8 ≤ r) :
    ‖cut K x - x‖ ≤ 8/3 * ‖K x - (r:ℂ) • x‖ := by
  rw [norm_sub_rev]
  refine bound (cut_projection K).one_sub x ?_
  refine le_trans ?_ (neg_le_abs _)
  linarith only [complement_nonpos hk x,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖(1-cut K) x‖)]

/-- The same projection rejects a negative approximate eigenvector. -/
theorem reject (hk : IsSelfAdjoint K) (x : E) (hr : r ≤ -3/8) :
    ‖cut K x‖ ≤ 8/3 * ‖K x - (r:ℂ) • x‖ := by
  refine bound (cut_projection K) x ?_
  refine le_trans ?_ (le_abs_self _)
  linarith only [cut_nonneg hk x,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖cut K x‖)]

#print axioms accept
#print axioms reject
end ADM.Slice.Branch.Sharp
