import GowdyArealSwitchAffine

/-! # The correspondence preserves the entire distribution of the absolute error -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open Physical (fixed)
open scoped InnerProductSpace
variable (e : Sign)

open ArealPrice
open scoped ENNReal


set_option maxHeartbeats 135000
theorem same_error (a q δ : ℝ) (z : Universe e) :
    areaLaw (state e q z) {b | δ ≤ |reading e a q-b|} =
      probability (atLog e a z) {u | δ ≤ |u|} :=
  (congrArg (fun ν : Measure ℝ => ν {b | δ ≤ |reading e a q-b|})
    (state_law e a q z)).trans (affine_error e (probability (atLog e a z)) a q δ)

theorem reciprocal_error (a b q δ : ℝ) (z : Universe e) :
    areaLaw (state e q z) {r | δ ≤ |reading e a q-r|} =
      probability (atLog e b z) {u | δ ≤ |reading e a u-b|} :=
  (same_error e a q δ z).trans ((calibration e a b δ (atLog e a z)).symm.trans
    (congrArg (fun x : Full => probability x {u | δ ≤ |reading e a u-b|})
      (transported e a b z)))

#print axioms same_error
#print axioms reciprocal_error

end ADM.Gowdy.ArealSwitch
