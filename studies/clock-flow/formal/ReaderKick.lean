import ClockFlow.Latch
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A stationary vector limits every later blank probability under
the same step. Conditioning is represented by an unnormalized vector.
The blank projection can be the dilation of an effect. -/
noncomputable section
namespace ClockFlow.Reader
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s z : H} {P : H → H} {q : ℝ}

theorem stays (U : H ≃ₗᵢ[ℂ] H) (fixed : U s = s)
    (size : ‖s‖ = 1) (ready : P s = s)
    (symm : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b)) (z : H) :
    ‖inner ℂ s z‖^2 ≤ ‖P (U z)‖^2 := by
  have t := Latch.false_read s (U z) size symm ready
  have j := U.inner_map_map s z
  rw [fixed] at j
  rw [j] at t
  exact pow_le_pow_left₀ (norm_nonneg _) t _

theorem passive (U : H ≃ₗᵢ[ℂ] H) (fixed : U s = s)
    (size : ‖s‖ = 1) (ready : P s = s)
    (symm : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    (hit : 0 < q) (luders : q ≤ ‖inner ℂ s z‖) :
    q ≤ ‖P (U z)‖^2/q := by
  rw [le_div_iff₀ hit,← sq]
  exact (pow_le_pow_left₀ hit.le luders 2).trans (stays U fixed size ready symm z)

theorem branch_sum {ι : Type*} [Fintype ι] (U : H ≃ₗᵢ[ℂ] H) (fixed : U s = s)
    (size : ‖s‖ = 1) (ready : P s = s)
    (symm : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b))
    (hit : 0 < q) (z : ι → H) :
    (∑ j, ‖inner ℂ s (z j)‖^2)/q ≤ (∑ j, ‖P (U (z j))‖^2)/q :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => stays U fixed size ready symm (z j)) hit.le

theorem zero_overlap (U : H ≃ₗᵢ[ℂ] H) (fixed : U s = s)
    (size : ‖s‖ = 1) (ready : P s = s)
    (symm : ∀ a b, inner ℂ (P a) b = inner ℂ a (P b)) (h : P (U z) = 0) :
    inner ℂ s z = 0 := by
  have l := stays U fixed size ready symm z
  rw [h,norm_zero] at l
  exact norm_eq_zero.mp (by nlinarith)

end ClockFlow.Reader
