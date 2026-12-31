import TorusCanonicalPhase
import TorusQuadraticSequence

/-! # Changing the detector with geometry produces exact global free propagation. -/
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
variable {s c a : ℝ} {u : Atlas s c} {P : instruments} {A : Finset Site}

/-- A finite target in free coordinates, expressed at the current geometry. -/
def install (s c t : ℝ) (P : instruments) := (geometry s c t).action.symm P

theorem install_apply (s c t : ℝ) (h : Supported A P.val) :
    (install s c t P).val = observe (dial s c A t).symm P.val :=
  (geometry s c t).symm_apply P h

theorem install_support (s c t : ℝ) (h : Supported A P.val) :
    Supported A (install s c t P).val := by
  rw [install_apply s c t h]
  exact (geometry s c t).installs h

theorem install_norm (s c t : ℝ) (P : instruments) :
    ‖(install s c t P).val‖ = ‖P.val‖ := by
  rw [install_apply s c t (region_ok P).1,observe_norm]

theorem install_star (s c t : ℝ) (P : instruments) :
    (install s c t (star P)).val = star (install s c t P).val := by
  rw [install_apply s c t (P:= star P) (region_ok P).2,install_apply s c t (region_ok P).1]
  exact observe_star ..

theorem install_sa (s c t : ℝ) (h : IsSelfAdjoint P.val) :
    IsSelfAdjoint (install s c t P).val := by
  unfold IsSelfAdjoint
  rw [←install_star,show star P = P by exact Subtype.ext h]

theorem install_continuous (s : ℝ) (hc : c ≠ 0) (P : instruments) (x : ↥neutral) :
    Continuous (fun t : ℝ => (install s c t P).val x) := by
  simp only [install_apply _ _ _ (region_ok P).1,preferred_inv _ _ _ hc,
    observe_apply,LinearIsometryEquiv.symm_symm]
  exact move (dial_continuous s c (region P))
    (P.val.continuous.comp (reverse (dial_continuous s c (region P)) x))

variable (w : Window u a) (r t : Reading a)
theorem install_exact (h : Supported A P.val) :
    observe (dial s c A r) (dynamics w r t (install s c t P)).val =
      observe (beam s c r t) P.val := by
  have hv : Supported A (dynamics w r t (install s c t P)).val :=
    evolveOp_support w r t _ (install_support s c t h)
  have eq := finite_change w r t (install s c t P)
  rw [Scheme.action_apply _ _ hv,install,StarAlgEquiv.apply_symm_apply] at eq
  exact eq

theorem closed_exact (Q : completed) :
    ((geometry s c r).closed
      (closedDynamics w r t ((geometry s c t).closed.symm Q))).val =
      observe (beam s c r t) Q.val := by
  have eq := closed_change w r t ((geometry s c t).closed.symm Q)
  rwa [StarAlgEquiv.apply_symm_apply] at eq

#print axioms install_apply
#print axioms install_support
#print axioms install_norm
#print axioms install_star
#print axioms install_sa
#print axioms install_continuous
#print axioms install_exact
#print axioms closed_exact

end ADM.Quantum.Osgood.Quadratic.Canonical
