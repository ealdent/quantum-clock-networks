import Formal.ClockGroupedCorrection

/-!
A second compression has no further effect. After one compression
the adjusted measurement leaves every surviving band intact up to
the same uniform replacement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection Witness
variable {K : Operator X} {E : I → ℝ} (P : Bands K E)
variable (s : SymmetricOp K) (M : Operator X)
include s
theorem unchanged (j : I) (u : X → ℂ) :
    mean (pinch P M) (P.part j u) = mean M (P.part j u) := by
  rw [pinched,sum_eq_single j]
  · rw [P.idem]
  · intro i _ k
    rw [P.split s,if_neg k]
    simp [mean,dot]
  simp

theorem compressed (m : ℕ) (t : ℝ) (u : X → ℂ) :
    mean (pinch P (adjusted P m t M)) u =
      share t m * mean (pinch P M) u + dust t m * (weight u - mean (pinch P M) u) := by
  rw [pinched]
  simp only [formula,unchanged P s,sum_add_distrib,← mul_sum,sum_sub_distrib,mass P,
    ← pinched]

end ClockNetwork.Grouped
