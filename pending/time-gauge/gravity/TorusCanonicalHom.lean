import TorusCanonicalObserve
import TorusQuadraticClosure

/-! # Conjugation by a physical unitary. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


variable (W : Physical) (P Q : End)

theorem observe_add : observe W (P+Q) = observe W P + observe W Q := by
  apply ContinuousLinearMap.ext; intro x
  simp [observe_apply]

theorem observe_mul : observe W (P*Q) = observe W P * observe W Q := by
  apply ContinuousLinearMap.ext; intro x
  simp [observe_apply]

theorem observe_smul (z : ℂ) : observe W (z • P) = z • observe W P := by
  apply ContinuousLinearMap.ext; intro x
  simp [observe_apply]

theorem observe_reverse : observe W.symm (observe W P) = P := by
  simpa using observe_inv W.symm P

def relabel (Y : Physical) : End ≃⋆ₐ[ℂ] End where
  toFun := observe Y
  invFun := observe Y.symm
  left_inv := observe_reverse Y
  right_inv := observe_inv Y
  map_add' := observe_add Y
  map_mul' := observe_mul Y
  map_star' := observe_star Y
  map_smul' z D := observe_smul Y D z

theorem observe_dist : dist (observe W P) (observe W Q) = dist P Q := by
  have h (X Y : End) : dist X Y = ‖X-Y‖ := dist_eq_norm_sub X Y
  rw [h,h,←show observe W (P-Q) =
    observe W P - observe W Q from map_sub (relabel W) P Q,observe_norm]

#print axioms observe_add
#print axioms observe_mul
#print axioms observe_smul
#print axioms observe_reverse
#print axioms observe_dist

end ADM.Quantum.Osgood.Quadratic.Canonical
