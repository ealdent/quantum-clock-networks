import SplitShiftFlow
import SplitAxialShell

/-! The spatial generator evaluated at the same site as its momentum. -/
noncomputable section
namespace ADM.Split.PointDD
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode ShiftFlow
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

def origin : Near := Near.fixed 0

def localShift (X : Vec R) : E := directed origin X

theorem origin_site (x : Cell n) : x + rot n (origin.steps n) = x := by
  funext i
  simp [origin, Near.fixed, rot]

theorem flat_grid (hz : AxialData.Flat z) (X : Vec R) :
    (localShift X).grid n z = (NodeShift.spatial X).grid n z := by
  rw [localShift, ← forward_eq, directed_grid hz, directed_grid hz]

theorem local_zero (p : ℝ) {a b : Cell n → ℝ}
    (ha : Dispersion.Axial a) (hb : Dispersion.Axial b) (t : ℝ) (X : Vec R) :
    (localShift X).grid n (AxialData.data p a b t) = 0 := by
  rw [flat_grid (AxialData.flat_data p a b t), ← eval_grid]
  exact AxialData.spatial_data p ha hb t X

#print axioms origin
#print axioms localShift
#print axioms origin_site
#print axioms flat_grid
#print axioms local_zero

end ADM.Split.PointDD
