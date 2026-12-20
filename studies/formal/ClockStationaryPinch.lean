import Formal.ClockChallengeClock

/-!
A device without an independent reference can keep exactly the
parts of an effect within each full energy eigenspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable {E : I → ℝ} (B : Bands H E) (M : Operator X)
open Selection

theorem effect (m : Effect M) : Effect (pinch B M) := by
  constructor
  · intro u v
    rw [← dual v (pinch B M u),Grouped.blocks,Grouped.blocks,map_sum]
    exact sum_congr rfl fun i _ => by rw [m.herm,dual]
  · intro u
    rw [pinched]
    exact sum_nonneg fun _ _ => m.lower _
  intro u
  rw [pinched]
  exact (sum_le_sum fun _ _ => m.upper _).trans_eq (Grouped.mass B u)

theorem conserved (s : SymmetricOp H) : Commute H (pinch B M) := by
  apply Commute.sum_right
  intro i _
  apply LinearMap.ext
  intro u
  simp only [Module.End.mul_apply,B.acts s,map_smul]
  exact B.value i _

theorem agrees [DecidableEq I] (s : SymmetricOp H) (i : I)
    (u : X → ℂ) (e : Eigen H (E i) u) :
    mean (pinch B M) u = mean M u := by
  simpa only [B.keeps i u e] using unchanged B s M i u

end ClockNetwork.Stationary
