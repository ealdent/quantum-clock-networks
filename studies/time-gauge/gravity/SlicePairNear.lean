import SlicePairTests
import SliceMeanPeriodic

/-! # Paired graph data imply commutation at nearby unequal times -/
noncomputable section
namespace ADM.Slice.Pair
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : X → ℝ} {x y p q : X} {h t s : ℝ}
variable {G : Field E} {f : Frame}

/-- Smooth periodic graphs within the classical frame patch over the marked
fundamental box and at both selected lifts, through the given left event. -/
structure Admissible (f : Frame) (t : ℝ) (F : X → ℝ) (x y : X) : Prop where
  smooth : ContDiff ℝ ∞ F
  periodic : ∀ i : Fin 3, Function.Periodic F ((2 * Real.pi) • TorusSpace.axis i)
  through : F x = t
  dom : ∀ z ∈ insert x (insert y slopeBox), jet (slopeGraph F) z ∈ f.dom

/-- Hypotheses are local in time at each spatial point. A section representation
may be chosen afresh for each admissible graph and pair, while the fiber E and
the event field G must agree across all choices. -/
structure Covers (f : Frame) (t h : ℝ) (G : Field E) : Prop where
  horizontal : ∀ z : X, jet (fun w : X => (t, w)) z ∈ f.dom
  planck : h ≠ 0
  symmetric : ∀ x, ∀ᶠ s in 𝓝 t, ∀ u v, G s x u v = G s x v u
  tests : ∀ x y, SlopeSeparated x y → ∀ F, Admissible f t F x y →
    ∃ r : Tests E h F x y, r.UnitAt G x ∧ r.UnitAt G y

namespace Covers

/-- Independent slopes for one common pair of events. The representation and
normals are allowed to depend on both slopes. -/
theorem tilts (c : Covers f t h G) (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ pq in 𝓝 ((0, 0) : X × X), ∃ n m : TiltIndex → Op E,
      TiltUnit (G t x) pq.1 n ∧ TiltUnit (G s y) pq.2 m ∧ ∀ i j, Commute (n i) (m j) := by
  filter_upwards [slopeTime_frame_realizes hxy c.horizontal] with s hs
  filter_upwards [hs] with pq hpq
  obtain ⟨F, hF, hdom⟩ := hpq
  obtain ⟨r, hx, hy⟩ := c.tests x y hxy F ⟨hF.smooth, hF.periodic, hF.left, hdom⟩
  exact ⟨r.n r.o x, r.n r.o y, hx.at_slope hF.left hF.slope_left,
    hy.at_slope hF.right hF.slope_right, r.commute c.planck hxy⟩

/-- One neighborhood of the second time works for all pairs of inverse-metric
contractions. It may shrink as x and y approach each other. -/
theorem near (c : Covers f t h G) (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ u v w z, Commute (G t x u v) (G s y w z) := by
  filter_upwards [c.tilts hxy, c.symmetric y] with s hs hsym
  exact tilt_metric_commute (c.symmetric x).self_of_nhds hsym hs

theorem near_entries (c : Covers f t h G) (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ i j k l, Commute (tiltMatrix (G t x) i j) (tiltMatrix (G s y) k l) :=
  (c.near hxy).mono fun _ hs => tilt_entries_commute hs

theorem dense_inverse (c : Covers f t h G) : DenseReads (inverseReads G) t := by
  apply DenseReads.of_periodic
  intro i j x y hxy
  exact (c.near_entries hxy).mono fun _ hs => hs i.1 i.2 j.1 j.2

end Covers
#print axioms Covers.tilts
#print axioms Covers.near
#print axioms Covers.dense_inverse
end ADM.Slice.Pair
