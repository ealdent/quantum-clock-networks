import TorusCanonicalAlgebra

/-! # Isometric detector changes on the norm-completed algebra. -/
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
namespace Scheme
attribute [local instance] end_star_continuous
local instance : IsTopologicalSemiring End := Closure.topological End

variable (S : Scheme)

def closed : completed ≃⋆ₐ[ℂ] completed :=
  Closure.extend (S:=instruments) (S.action) (S.action_iso)

theorem closed_include (Q : instruments) :
    S.closed (includeOp Q) = includeOp (S.action Q) :=
  Closure.extend_inc (S:=instruments) _ (S.action_iso) Q

theorem closed_isometry : Isometry (S.closed) :=
  Closure.extend_isometry (S:=instruments) _ (S.action_iso)

theorem closed_norm (P : completed) : ‖S.closed P‖ = ‖P‖ := by
  have hd := (S.closed_isometry).dist_eq P 0
  exact (completed_dist_zero _).symm.trans
    ((congrArg (dist (S.closed P)) (map_zero (S.closed))).symm.trans
      (hd.trans (completed_dist_zero P)))


theorem inverse_include (P : instruments) :
    S.closed.symm (includeOp P) = includeOp (S.action.symm P) := by
  apply S.closed.injective
  exact (S.closed.apply_symm_apply _).trans
    ((S.closed_include _).trans (congrArg includeOp (S.action.apply_symm_apply P))).symm

theorem inverse_iso : Isometry S.closed.symm :=
  Closure.iso_inverse _ S.closed_isometry
#print axioms closed_include
#print axioms closed_isometry
#print axioms closed_norm
#print axioms inverse_include
#print axioms inverse_iso

end Scheme

end ADM.Quantum.Osgood.Quadratic.Canonical
