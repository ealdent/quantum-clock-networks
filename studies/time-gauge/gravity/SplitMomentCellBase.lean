import SplitCloud
import SplitCost
import SplitPeak

/-! # The unsmeared cell operator at unit site amplitude -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick SplitADM
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

def cell (j : ℕ) (s : Site (W.index j)) : Grid.Op Wave.Cube.Frequency Slot :=
  ((Cloud.t j : ℂ)⁻¹ ^ 10) •
    (expand (W.index j) (.add kinetic potential) s).wick (W.system (W.index j) Slot)

/-- One center has no overlap with any of the other three. -/
def Isolated {n : ℕ} (x y z w : Site n) : Prop :=
  (y ∉ Cost.overlaps x ∧ z ∉ Cost.overlaps x ∧ w ∉ Cost.overlaps x) ∨
  (x ∉ Cost.overlaps y ∧ z ∉ Cost.overlaps y ∧ w ∉ Cost.overlaps y) ∨
  (x ∉ Cost.overlaps z ∧ y ∉ Cost.overlaps z ∧ w ∉ Cost.overlaps z) ∨
  (x ∉ Cost.overlaps w ∧ y ∉ Cost.overlaps w ∧ z ∉ Cost.overlaps w)

#print axioms cell
#print axioms Isolated
end ADM.Split.Moment
