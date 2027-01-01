import SliceNormal
import SliceLorentz

/-! # The smooth inverse of the adapted frame -/
noncomputable section
namespace ADM.Slice.Frame
open scoped ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 960000

variable (f : Frame) {z : Jet}

/-- Synthesis of an ambient velocity from the lapse and shift. -/
def spanMap (z : Jet) : V →L[ℝ] V := Lorentz.adapted z (f.n z)

theorem spanMap_apply (z : Jet) (w : V) : f.spanMap z w = w.1 • f.n z + z.2 w.2 := rfl

def spanEquiv (hz : z ∈ f.dom) : V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective (f.spanMap z).toLinearMap (Lorentz.splitting f hz).1
    ).toContinuousLinearEquiv

theorem spanEquiv_apply (hz : z ∈ f.dom) (w : V) :
    f.spanEquiv hz w = w.1 • f.n z + z.2 w.2 := rfl

theorem spanMap_invertible (hz : z ∈ f.dom) : (f.spanMap z).IsInvertible :=
  ⟨f.spanEquiv hz,rfl⟩

theorem spanMap_smooth (hz : z ∈ f.dom) : ContDiffAt ℝ ∞ f.spanMap z :=
  ((contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ X)).smulRight (f.smoothAt hz)).add
    (contDiffAt_snd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ X)))

/-- The inverse is total as a function of jets. Its claims below all require
membership in the spacelike frame patch. -/
def coefficients (z : Jet) : V →L[ℝ] V := (f.spanMap z).inverse

theorem coefficients_smooth (hz : z ∈ f.dom) : ContDiffAt ℝ ∞ f.coefficients z :=
  (f.spanMap_invertible hz).contDiffAt_map_inverse.comp z (f.spanMap_smooth hz)

theorem coefficients_iff (hz : z ∈ f.dom) (v w : V) :
    f.coefficients z v = w ↔ v = w.1 • f.n z + z.2 w.2 :=
  (f.spanMap_invertible hz).inverse_apply_eq

/-- Agreement with the metric projection, despite smoothness having been
derived entirely from the normal and the differential of the immersion. -/
theorem coefficients_formula (hz : z ∈ f.dom) (v : V) :
    f.coefficients z v = (-(f.g z.1 v (f.n z)),f.up z ((f.g z.1 v).comp z.2)) :=
  (f.coefficients_iff hz _ _).mpr (f.split_formula hz v)

theorem spanMap_coefficients (hz : z ∈ f.dom) (v : V) :
    f.spanMap z (f.coefficients z v) = v :=
  ((f.coefficients_iff hz _ _).mp rfl).symm

theorem coefficients_spanMap (hz : z ∈ f.dom) (w : V) :
    f.coefficients z (f.spanMap z w) = w :=
  (f.coefficients_iff hz _ _).mpr rfl

#print axioms spanMap_invertible
#print axioms spanMap_smooth
#print axioms coefficients_smooth
#print axioms coefficients_formula
#print axioms spanMap_coefficients
#print axioms coefficients_spanMap
end ADM.Slice.Frame
