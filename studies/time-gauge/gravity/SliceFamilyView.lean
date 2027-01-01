import SliceFamilyCoeff

/-! # Exact multiplication and time translation on the physical history space -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Einstein (segmentFrame segment_jet)

variable {s c a T ε t r : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

open Pair Shift

/-- The multiplication coefficients are evaluated directly in the common jet patch. -/
theorem meter_metric (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) :
    meter (fun η => (commonFrame b q hT (parameter hT η)).g (t,x) (tiltAxis i) (tiltAxis j))
        ((lower_bounds b q hT x).cont t i j) ((lower_bounds b q hT x).bound t i j) =
      view t (cov b γ T x i j) (cov_cont b q hT x i j) (cov_bound b q x i j) :=
  (Fiber.entry_view_iff (lower_bounds b q hT x) t i j _ _ _).mpr (lower_shift b q hT x ht i j)

theorem meter_inverse (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) :
    meter (fun η => Dual.scalar (commonFrame b q hT (parameter hT η)) (t,x)
        (tiltAxis i) (tiltAxis j))
        ((upper_bounds b q hT x).cont t i j) ((upper_bounds b q hT x).bound t i j) =
      view t (dual b q x i j) (dual_cont b q hT x i j) (dual_bound b q x i j) :=
  (Fiber.entry_view_iff (upper_bounds b q hT x) t i j _ _ _).mpr (upper_shift b q hT x ht i j)

/-- At each chosen spatial point x, a spatially repeated block as in the fiber model. -/
def field (x : X) : Pair.Field H := Fiber.inverse (upper b q hT x) (upper_bounds b q hT x)

def block (x : X) : ℝ → X → Block H := Fiber.metric (lower b q hT x) (lower_bounds b q hT x)

theorem onBox (x : X) (t : ℝ) : OnBox (field b q hT x) (block b q hT x) t :=
  Fiber.onBox (upper_bounds b q hT x) (lower_bounds b q hT x) (dual_at b q hT x t)

theorem graphLaw (x : X) (d : ↥(band T)) (t : ℝ) :
    GraphLaw (commonFrame b q hT d) t (field b q hT x) :=
  Fiber.graphLaw (upper_bounds b q hT x) (fun z _ => horizontal_mem b q hT t z)

theorem metric_entry (x : X) (ht : |t| ≤ T/2) (y : X) (i j : TiltIndex) :
    block b q hT x t y i j =
      view t (cov b γ T x i j) (cov_cont b q hT x i j) (cov_bound b q x i j) :=
  meter_metric b q hT x ht i j

theorem inverse_entry (x : X) (ht : |t| ≤ T/2) (y : X) (i j : TiltIndex) :
    tiltMatrix (field b q hT x t y) i j =
      view t (dual b q x i j) (dual_cont b q hT x i j) (dual_bound b q x i j) := by
  rw [field,Fiber.inverse_entry]
  exact meter_inverse b q hT x ht i j

theorem fits_metric (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) :
    Fits (field b q hT x) (block b q hT x) t
      (view t (cov b γ T x i j) (cov_cont b q hT x i j) (cov_bound b q x i j)) :=
  Fiber.fits_view_metric (frame := commonFrame b q hT (parameter hT 0))
    (upper_bounds b q hT x) (lower_bounds b q hT x) (dual_at b q hT x t)
    (fun z _ => horizontal_mem b q hT t z) i j _ _ _ (lower_shift b q hT x ht i j)

theorem fits_inverse (x : X) (ht : |t| ≤ T/2) (i j : TiltIndex) :
    Fits (field b q hT x) (block b q hT x) t
      (view t (dual b q x i j) (dual_cont b q hT x i j) (dual_bound b q x i j)) :=
  Fiber.fits_view_inverse (frame := commonFrame b q hT (parameter hT 0))
    (upper_bounds b q hT x) (lower_bounds b q hT x) (dual_at b q hT x t)
    (fun z _ => horizontal_mem b q hT t z) i j _ _ _ (upper_shift b q hT x ht i j)

#print axioms meter_metric
#print axioms meter_inverse
#print axioms onBox
#print axioms graphLaw
#print axioms metric_entry
#print axioms inverse_entry
#print axioms fits_metric
#print axioms fits_inverse

end ADM.Slice.Family
