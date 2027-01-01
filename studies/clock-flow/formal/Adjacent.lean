import ClockFlow.HalfSignal
import Mathlib.Tactic.Module

/-! A record obstruction intrinsic to this calibration. The same
probe at adjacent labels has a signed mean commutator determined
by the positive square root. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

namespace Polar
variable (P : Polar E)

theorem contract (x : E) : ‖P.C x‖ ^ 2 + ‖P.R x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,P.symm,P.defect,
    inner_add_right,P.skew,real_inner_self_eq_norm_sq]
  ring

theorem dominates (x : E) : ‖P.C x‖ ^ 2 ≤ inner ℝ x (P.C x) := by
  have f := P.positive (x-P.C x)
  have g := P.positive (P.R x)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    P.symm x (P.C x) |>.symm,real_inner_self_eq_norm_sq] at f
  rw [P.commute,P.skew] at g
  have r : P.R (P.R (P.C x)) = P.C (P.C (P.C x)) - P.C x := by
    rw [P.defect (P.C x)]
    abel
  rw [r,inner_sub_right] at g
  rw [P.symm] at f
  linarith

theorem clock_step (x : E) : tick P.U 1 x = P.U x := by rw [tick,zpow_one]

theorem opposite (x : E) : tick P.U (-1) x = -((P.C+P.R) ((P.C+P.R) x)) := by
  apply P.U.injective
  rw [← P.clock_step,← join,add_neg_cancel,origin,P.operator,map_neg,map_neg,
    neg_neg]
  change _ = (P.C-P.R) ((P.C-P.R) ((P.C+P.R) ((P.C+P.R) x)))
  rw [P.forth,P.forth]

theorem velocity (x : E) :
    tick P.U 1 x - tick P.U (-1) x = (4:ℝ) • P.C (P.R x) := by
  rw [P.clock_step,P.opposite,P.operator]
  change -((P.C-P.R) ((P.C-P.R) x)) - _ = _
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add,P.commute]
  module

theorem synced (x : E) : P.R (P.U x) = P.U (P.R x) := by
  have h (v : E) : P.R (P.phase v) = P.phase (P.R v) := by
    change P.R (P.C v - P.R v) = P.C (P.R v) - P.R (P.R v)
    rw [map_sub,P.commute]
  rw [P.operator,P.operator,map_neg,h,h]

theorem signed (x : E) : P.probe x x (-1) = -P.probe x x 1 := by
  rw [probe,probe,← neg_neg (inner ℝ x (P.R (tick P.U (-1) x))),← P.skew,
    adjoint P.U (-1),neg_neg,P.clock_step,P.clock_step,P.synced,real_inner_comm]

theorem adjacent_cost (x : E) :
    -P.probe x x 1 = 2 * inner ℝ (P.R x) (P.C (P.R x)) := by
  have h : P.probe x x 1 - P.probe x x (-1) =
      -4 * inner ℝ (P.R x) (P.C (P.R x)) := by
    rw [probe,probe,← inner_sub_right,← map_sub,P.velocity,map_smul,real_inner_smul_right,
      ← neg_neg (inner ℝ x _),← P.skew]
    ring
  rw [P.signed] at h
  linarith

end Polar
end ClockFlow.Arrow
