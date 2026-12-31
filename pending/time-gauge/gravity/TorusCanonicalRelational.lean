import TorusCanonicalContinuous

/-! # Exact conformal description of every bounded detector in the completed mode algebra. -/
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


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
variable {s c a : ℝ} {u : Atlas s c}
variable (w : Window u a) (r t : Reading a)

theorem finite_change (P : instruments) :
    ((geometry s c r).action (dynamics w r t P)).val =
    observe (beam s c r t) ((geometry s c t).action P).val := by
  have hp := (region_ok P).1
  have ht : Supported (region P) (dynamics w r t P).val :=
    evolveOp_support w r t P hp
  rw [Scheme.action_apply _ _ ht,Scheme.action_apply _ _ hp,dynamics_apply w r t P hp]
  exact calibrated s _ _ u.branch r hp (transport_supported w r.property t.property hp)

theorem closed_change (P : completed) :
    ((geometry s c r).closed (closedDynamics w r t P)).val =
    observe (beam s c r t) ((geometry s c t).closed P).val := by
  have hi : Isometry (fun Y : completed => Y.val) := fun _ _ => rfl
  have ho : Isometry (observe (beam s c r t)) :=
    Isometry.of_dist_eq (observe_dist _)
  refine includeOp_dense.induction_on (p:=fun Q => ((geometry s c r).closed
    (closedDynamics w r t Q)).val = observe (beam s c r t) ((geometry s c t).closed Q).val) P
    (isClosed_eq (hi.comp ((geometry s c r).closed_isometry.comp
      (closedDynamics_isometry w r t))).continuous (ho.comp
      (hi.comp (geometry s c t).closed_isometry)).continuous) ?_
  intro Q
  rw [closedDynamics_include,Scheme.closed_include,Scheme.closed_include,includeOp_val,includeOp_val]
  exact finite_change w r t Q

#print axioms finite_change
#print axioms closed_change

end ADM.Quantum.Osgood.Quadratic.Canonical
