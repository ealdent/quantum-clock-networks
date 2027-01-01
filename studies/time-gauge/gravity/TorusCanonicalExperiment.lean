import TorusCanonicalInstall
import TorusQuadraticTwoPoint

/-! # Physical instruments and their calibrated comparison from any two states of expansion. -/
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
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

/-- Physical state preparation at the initial reading and decoding at the
final reading. These are unitaries on the translation-neutral space. -/
def experiment : Physical :=
  (continuousDial s c A r).trans
    ((between (clockU β ρ w) r t).trans (continuousDial s c A t).symm)

def comparison : Physical :=
  (continuousDial s c A r).trans
    ((TwoPoint.hybrid ρ w A β r t).trans (continuousDial s c A t).symm)

def mismatch (x : ↥neutral) :=
  ‖experiment ρ w A β r t x - comparison ρ w A β r t x‖

theorem mismatch_eq (x : ↥neutral) :
    mismatch ρ w A β r t x =
      TwoPoint.hybridError ρ w A (continuousDial s c A r x) β r t := by
  simp only [mismatch,experiment,comparison,TwoPoint.hybridError,LinearIsometryEquiv.trans_apply,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem mismatch_lip (x y : ↥neutral) :
    mismatch ρ w A β r t x ≤ mismatch ρ w A β r t y + 2 * dist x y := by
  let X := experiment ρ w A β r t
  let Y := comparison ρ w A β r t
  have h := (dist_triangle (X x) (X y) (Y x)).trans
    (add_le_add le_rfl (dist_triangle (X y) (Y y) (Y x)))
  rw [X.isometry.dist_eq,Y.isometry.dist_eq,dist_comm y x] at h
  unfold mismatch
  rw [← dist_eq_norm,← dist_eq_norm]
  exact h.trans_eq (by change _ = dist (X y) (Y y) + 2 * dist x y; ring)

theorem comparison_local {P : End} (hp : Supported A P) :
    observe (comparison ρ w A β r t) P = observe (beam s c r t) P := by
  have eq := preferred_inv s c A u.branch t P
  have gs : Supported A (observe (dial s c A t).symm P) :=
    (geometry s c t).installs hp
  have ht := transport_supported w r.property t.property gs
  have h := TwoPoint.cancel ρ w A gs β r t
  rw [comparison,←observe_trans,←observe_trans,←eq,preferred _ _ _ u.branch,
    show observe (TwoPoint.hybrid ρ w A β r t) _ = transport s c A r t _ from
      ContinuousLinearMap.ext h,calibrated s A t u.branch r gs ht,observe_inv]

#print axioms mismatch_eq
#print axioms mismatch_lip
#print axioms comparison_local

end ADM.Quantum.Osgood.Quadratic.Canonical
