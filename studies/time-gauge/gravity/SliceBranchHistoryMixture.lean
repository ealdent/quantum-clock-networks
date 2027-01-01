import SliceBranchTensorBase
import SliceBranchPinchMix

/-! # A complex moment estimate against the classical branch mixture -/
noncomputable section
namespace ADM.Slice.Branch.History
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : Op E} {x y : E} {α β : ℂ} {ε : ℝ}

/-- Expectation of a scalar pair under the probabilities from the initial arms. -/
def mix (α β : ℂ) (r l : ℝ) : ℝ := ‖α‖^2 * r + ‖β‖^2 * l

private theorem inner_proj (hp : IsStarProjection P) (x : E) :
    ⟪x,P x⟫_ℂ = (born P x : ℂ) := by
  have h : ⟪P x,P x⟫_ℂ = ⟪x,P (P x)⟫_ℂ := hp.isSelfAdjoint.isSymmetric _ _
  rw [← ContinuousLinearMap.mul_apply,show P * P = P from hp.isIdempotentElem] at h
  rw [projection_born hp.isSelfAdjoint hp.isIdempotentElem,← h]
  exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) _).trans (Complex.ofReal_pow _ _).symm

theorem diagonal_error (hp : IsStarProjection P) {z : E} (hz : ‖z‖ = 1)
    (hw : ‖α‖^2 + ‖β‖^2 = 1) (r l : ℝ) :
    ‖⟪z,Tensor.diagonal P r l z⟫_ℂ - (mix α β r l:ℂ)‖ =
      |r-l| * |born P z - ‖α‖^2| := by
  have ho : IsStarProjection (1-P) :=
    ⟨other_idem hp.isIdempotentElem,other_self hp.isSelfAdjoint⟩
  have hh : ⟪z,Tensor.diagonal P r l z⟫_ℂ - (mix α β r l:ℂ) =
      (((r-l) * (born P z - ‖α‖^2):ℝ):ℂ) := by
    rw [Tensor.diagonal,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,inner_add_right,inner_smul_right,inner_smul_right,
      inner_proj hp,inner_proj ho,born_compl,hz,one_pow,mix,show ‖β‖^2 = 1-‖α‖^2 by
        linarith only [hw]]
    push_cast
    ring
  rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_mul]

/-- Controls both real and imaginary parts. The observable A can be an
ordered product of noncommuting Hermitian factors. -/
theorem mixture_bound (hp : IsStarProjection P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hl : ‖P x - x‖ ≤ ε) (hr : ‖P y‖ ≤ ε) (he : ε ≤ 1/4)
    (A : Op E) (r l : ℝ) :
    let z := normalized (α • x + β • y)
    ‖⟪z,A z⟫_ℂ - (mix α β r l:ℂ)‖ ≤
      ‖A z - Tensor.diagonal P r l z‖ + |r-l| * (2*ε) := by
  have h₀ : 0 ≤ ε := (norm_nonneg _).trans hr
  have hA (v : E) : 0 ≤ born P v ∧ born P v ≤ ‖v‖^2 := by
    rw [projection_born hp.isSelfAdjoint hp.isIdempotentElem]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _)
      (projection_contract hp.isSelfAdjoint hp.isIdempotentElem v) 2⟩
  obtain ⟨h₁,h₂⟩ := initial_separation hp.isSelfAdjoint hp.isIdempotentElem hx hl hr
  obtain ⟨hs,_,hn⟩ := separated hp.isSelfAdjoint hA hx hy hw h₁ h₂
  have hz := (normalized_ready hs (by nlinarith only [he,h₀])).2
  rw [Real.sqrt_sq h₀] at hn
  intro z
  rw [← sub_add_sub_cancel ⟪z,A z⟫_ℂ ⟪z,Tensor.diagonal P r l z⟫_ℂ (mix α β r l:ℂ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [show ‖z‖ = 1 from hz,one_mul])
  · rw [diagonal_error hp hz hw]
    exact mul_le_mul_of_nonneg_left (hn.trans (by nlinarith only [h₀,he])) (abs_nonneg _)

#print axioms mixture_bound
end ADM.Slice.Branch.History
