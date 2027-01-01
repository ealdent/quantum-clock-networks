import TorusCanonicalActs
import TorusQuadraticDynamics

/-! # Restriction to physical states and reading a bounded instrument. -/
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


/-- Charge-zero physical Hilbert unitaries. -/
abbrev Physical := ↥neutral ≃ₗᵢ[ℂ] ↥neutral

def Admissible.restrict (h : Admissible U) : Physical where
  toLinearMap := (U.toLinearEquiv.toLinearMap.comp neutral.subtype).codRestrict
    neutral (fun x => (h.charge x.val).mpr x.property)
  invFun x := ⟨U.symm x.val,(h.inv.charge x.val).mpr x.property⟩
  norm_map' x := U.norm_map x.val
  left_inv x := Subtype.ext (U.symm_apply_apply x.val)
  right_inv x := Subtype.ext (U.apply_symm_apply x.val)

theorem Admissible.restrict_apply (h : Admissible U) (x : ↥neutral) :
    (h.restrict x).val = U x.val := rfl

theorem Admissible.restrict_inv (h : Admissible U) :
    h.inv.restrict = h.restrict.symm := LinearIsometryEquiv.ext fun _ => rfl

theorem Admissible.restrict_then (h : Admissible U) (k : Admissible V) :
    (h.thenDo k).restrict = h.restrict.trans k.restrict := LinearIsometryEquiv.ext fun _ => rfl

def observe (W : Physical) (P : End) : End :=
  W.symm.toContinuousLinearEquiv.toContinuousLinearMap *
    P * W.toContinuousLinearEquiv.toContinuousLinearMap

variable (W Z : Physical) (P Q : End)

theorem observe_apply (x : ↥neutral) : observe W P x = W.symm (P (W x)) := rfl

theorem observe_trans :
    observe W (observe Z P) = observe (W.trans Z) P := by
  exact ContinuousLinearMap.ext fun _ => rfl

theorem observe_inv : observe W (observe W.symm P) = P := by
  apply ContinuousLinearMap.ext; intro x
  simp [observe_apply]

theorem observe_move : observe W P = Q ↔ P = observe W.symm Q := by
  constructor
  · rintro rfl
    simpa using (observe_inv W.symm P).symm
  rintro rfl
  exact observe_inv W Q

theorem observe_star :
    observe W (star P) = star (observe W P) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,observe_apply,observe_apply,
    ← W.inner_map_map y,LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.adjoint_inner_right,LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]

theorem observe_norm_le : ‖observe W P‖ ≤ ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x => ?_
  rw [observe_apply,LinearIsometryEquiv.norm_map]
  exact (P.le_opNorm _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem observe_norm : ‖observe W P‖ = ‖P‖ := by
  refine le_antisymm (observe_norm_le ..) ?_
  have h := observe_norm_le W.symm (observe W P)
  rw [show observe W.symm (observe W P) = P by simpa using observe_inv W.symm P] at h
  exact h

#print axioms Admissible.restrict_apply
#print axioms Admissible.restrict_inv
#print axioms Admissible.restrict_then
#print axioms observe_apply
#print axioms observe_trans
#print axioms observe_inv
#print axioms observe_move
#print axioms observe_star
#print axioms observe_norm_le
#print axioms observe_norm

end ADM.Quantum.Osgood.Quadratic.Canonical
