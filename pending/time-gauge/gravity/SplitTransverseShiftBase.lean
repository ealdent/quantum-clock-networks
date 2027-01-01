import SplitEvenNodeBase
import SplitShiftFlowBase
import SplitAxialShell

/-! A shift in the second component and its transverse response on the lattice. -/
noncomputable section
namespace ADM.Split.TransverseShift
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open ShiftFlow (strain vary)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ}

def cross (u : R) : Vec R := fun k => if k = 1 then u else 0

def density (z : Raw n) (o : Near) (U V : Cell n → ℝ) (x : Cell n) : ℝ :=
  2 * momentumAt z x 0 0 * gridDiff n 0 r1 U x *
    SplitLimit.shift n (o.steps n) (gridDiff n 0 r1 V) x +
  momentumAt z x 1 1 *
    (2 * U x * SplitLimit.shift n (o.steps n) (gridDiff n 1 r1 (gridDiff n 1 r1 V)) x +
     4 * gridDiff n 1 r1 U x * SplitLimit.shift n (o.steps n) (gridDiff n 1 r1 V) x)

#print axioms cross
#print axioms density

end ADM.Split.TransverseShift
