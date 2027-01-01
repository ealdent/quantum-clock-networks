import SliceFamilyView

/-! # One spacetime field, retaining each point's actual metric coefficients -/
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

theorem frames_covered (d : ℝ) (p : V) : Dual.Covered (frames b q hT d) p :=
  ⟨_,horizontal_frame b q hT d p.1 p.2⟩

theorem frames_g_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × V => (frames b q hT z.1).g z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (joint_g (segmentFrame b q) (cut_smooth hT)).contDiffAt
    ((events_open _ _).mem_nhds (frames_covered b q hT z.1 z.2))

theorem frames_scalar_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × V => Dual.scalar (frames b q hT z.1) z.2) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (joint_scalar (segmentFrame b q) (cut_smooth hT)).contDiffAt
    ((events_open _ _).mem_nhds (frames_covered b q hT z.1 z.2))

/-- The diagonal choice samples each actual x. No spatial repetition is assumed. -/
def spacetime : Pair.Field H := fun t x => field b q hT x t x

def tensor : ℝ → X → Block H := fun t x => block b q hT x t x

theorem spacetime_inverse (t : ℝ) : OnBox (spacetime b q hT) (tensor b q hT) t :=
  ⟨fun x hx => (onBox b q hT x t).symmetric x hx,
    fun x hx => (onBox b q hT x t).inverse x hx⟩

theorem spacetime_commute (t r : ℝ) (x y : X) (v w v' w' : V) :
    Commute (spacetime b q hT t x v w) (spacetime b q hT r y v' w') :=
  Fiber.inverse_commute (upper_bounds b q hT x) (upper_bounds b q hT y) t r x y v w v' w'

theorem spacetime_graph (d : ↥(band T)) (t : ℝ) :
    GraphLaw (commonFrame b q hT d) t (spacetime b q hT) :=
  ⟨fun z _ => horizontal_mem b q hT t z,
    fun x _ y _ _ F _ => spacetime_commute b q hT (F x) (F y) x y _ _ _ _⟩

theorem tensor_view (ht : |t| ≤ T/2) (x : X) (i j : TiltIndex) :
    tensor b q hT t x i j =
      view t (cov b γ T x i j) (cov_cont b q hT x i j) (cov_bound b q x i j) :=
  metric_entry b q hT x ht x i j

theorem spacetime_view (ht : |t| ≤ T/2) (x : X) (i j : TiltIndex) :
    tiltMatrix (spacetime b q hT t x) i j =
      view t (dual b q x i j) (dual_cont b q hT x i j) (dual_bound b q x i j) :=
  inverse_entry b q hT x ht x i j

#print axioms frames_g_smooth
#print axioms frames_scalar_smooth
#print axioms spacetime_inverse
#print axioms spacetime_graph
#print axioms tensor_view
#print axioms spacetime_view

end ADM.Slice.Family
