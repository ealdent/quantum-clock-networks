import SliceFiber
import SliceDualSmooth

/-! # Producing the multiplier coefficients by evaluating a spacetime frame -/
noncomputable section
namespace ADM.Slice.Fiber

open Pair Shift Set
open scoped ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

/-- Each slice can sample its own compact set of covered events. -/
structure CoveredPath (f : Frame) (p : ℝ → ℝ → V) : Prop where
  cont : ∀ t, Continuous (p t)
  compact : ∀ t, ∃ K : Set V, IsCompact K ∧ (∀ y ∈ K, Dual.Covered f y) ∧ ∀ η, p t η ∈ K

def upper (f : Frame) (p : ℝ → ℝ → V) : Coeff :=
  fun t η i j => Dual.scalar f (p t η) (tiltAxis i) (tiltAxis j)

def lower (f : Frame) (p : ℝ → ℝ → V) : Coeff :=
  fun t η i j => f.g (p t η) (tiltAxis i) (tiltAxis j)

variable {f : Frame} {p : ℝ → ℝ → V}

namespace CoveredPath

theorem covered (hp : CoveredPath f p) (t η : ℝ) : Dual.Covered f (p t η) := by
  obtain ⟨_,_,hc,hr⟩ := hp.compact t
  exact hc _ (hr η)

theorem dual (hp : CoveredPath f p) (t : ℝ) : DualAt (upper f p) (lower f p) t :=
  ⟨fun η i j => Dual.scalar_symm f (p t η) (tiltAxis i) (tiltAxis j),
    fun η => Dual.scalar_left (hp.covered t η),
    fun η => Dual.scalar_right (hp.covered t η)⟩

private theorem bounded (hp : CoveredPath f p) (M : V → V →L[ℝ] V →L[ℝ] ℝ)
    (hM : ∀ y, Dual.Covered f y → ContDiffAt ℝ ∞ M y) :
    Bounds (fun t η i j => M (p t η) (tiltAxis i) (tiltAxis j)) := by
  have hc (i j : TiltIndex) (y : V) (h : Dual.Covered f y) :
      ContinuousAt (fun z => M z (tiltAxis i) (tiltAxis j)) y :=
    (((hM y h).clm_apply (contDiffAt_const (c := tiltAxis i))).clm_apply
      (contDiffAt_const (c := tiltAxis j))).continuousAt
  constructor
  · intro t i j
    exact continuous_iff_continuousAt.mpr fun η =>
      (hc i j _ (hp.covered t η)).comp (hp.cont t).continuousAt
  · intro t i j
    obtain ⟨K,hK,hcov,hr⟩ := hp.compact t
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
      (f := fun y => M y (tiltAxis i) (tiltAxis j))
      (fun y hy => (hc i j y (hcov y hy)).continuousWithinAt)
    exact ⟨C, fun η => by simpa only [Real.norm_eq_abs] using hC _ (hr η)⟩

theorem upper_bounds (hp : CoveredPath f p) : Bounds (upper f p) :=
  hp.bounded (Dual.scalar f) (fun _ h => Dual.scalar_smooth h (Dual.ambient_smooth h))

theorem lower_bounds (hp : CoveredPath f p) : Bounds (lower f p) :=
  hp.bounded f.g (fun _ h => Dual.ambient_smooth h)

def field (hp : CoveredPath f p) : Pair.Field H := inverse (upper f p) hp.upper_bounds

def block (hp : CoveredPath f p) : ℝ → X → Block H := metric (lower f p) hp.lower_bounds

theorem onBox (hp : CoveredPath f p) (t : ℝ) : OnBox hp.field hp.block t :=
  Fiber.onBox hp.upper_bounds hp.lower_bounds (hp.dual t)

end CoveredPath

#print axioms CoveredPath.dual
#print axioms CoveredPath.upper_bounds
#print axioms CoveredPath.lower_bounds
#print axioms CoveredPath.onBox

end ADM.Slice.Fiber
