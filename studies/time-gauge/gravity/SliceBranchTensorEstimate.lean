import SliceBranchTensorBase

/-! # Propagate the launch decomposition with the actual unitary -/
noncomputable section
namespace ADM.Slice.Branch.Tensor
open Pair
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A : Op E} {x y : E} {ε r s C : ℝ}

/-- The sharp split is needed only on the inputs. U and A need not commute
with the projection. The scale in the estimate is the reading contrast. -/
theorem estimate (hp : IsStarProjection P) (U : E ≃ₗᵢ[ℂ] E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : ε ≤ 1/4)
    (hl : ‖P x - x‖ ≤ ε) (hr : ‖P y‖ ≤ ε) (hc : |r-s| ≤ C)
    (ha : ‖A (U x) - (r:ℂ) • U x‖ ≤ ε)
    (hb : ‖A (U y) - (s:ℂ) • U y‖ ≤ ε) (α β : ℂ) :
    let z := normalized (α • x + β • y)
    ‖A (U z) - U (diagonal P r s z)‖ ≤ 4 * ((1+C) * ε) := by
  let V : Op E := U.toContinuousLinearEquiv.toContinuousLinearMap
  let R := A * V - V * diagonal P r s
  have hR (z : E) : R z = A (U z) - U (diagonal P r s z) := rfl
  have bound (z : E) (a : ℝ) (h₁ : ‖A (U z) - (a:ℂ) • U z‖ ≤ ε)
      (h₂ : ‖diagonal P r s z - (a:ℂ) • z‖ ≤ C * ε) : ‖R z‖ ≤ (1+C) * ε := by
    rw [hR,← sub_sub_sub_cancel_right (A (U z)) (U (diagonal P r s z)) ((a:ℂ) • U z)]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul,one_mul]
    refine add_le_add h₁ ?_
    rw [← map_smul,← map_sub,LinearIsometryEquiv.norm_map]
    exact h₂
  have hz₁ := bound x r ha (by
    rw [left]
    exact mul_le_mul hc hl (norm_nonneg _) ((abs_nonneg _).trans hc))
  have hz₂ := bound y s hb (by
    rw [right]
    exact mul_le_mul hc hr (norm_nonneg _) ((abs_nonneg _).trans hc))
  exact plane hp hx hy (hl.trans he) (hr.trans he) hz₁ hz₂ α β

#print axioms estimate
end ADM.Slice.Branch.Tensor
