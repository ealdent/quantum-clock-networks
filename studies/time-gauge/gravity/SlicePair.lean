import SlicePairConormal

/-! # Commutation of the four-dimensional event metric from conormal probes -/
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

/-- It suffices to test the conormal coordinate at each point with that
covector frozen across the local section chart. No rule for separately
measuring time or spatial components is postulated. -/
structure Compressed (f : Frame) (t h : ℝ) (G : Field E) : Prop where
  horizontal : ∀ z : X, jet (fun w : X => (t, w)) z ∈ f.dom
  planck : h ≠ 0
  symmetric : ∀ x, ∀ᶠ s in 𝓝 t, ∀ u v, G s x u v = G s x v u
  tests : ∀ x y, SlopeSeparated x y → ∀ F, Admissible f t F x y →
    ∃ r : ConormalTests E h F x y,
      TiltUnit (G (r.χ r.o x).1 (r.χ r.o x).2) (slope F x) (r.n x) ∧
      TiltUnit (G (r.χ r.o y).1 (r.χ r.o y).2) (slope F y) (r.n y)

namespace Compressed

theorem contractions (c : Compressed f t h G) (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ᶠ pq in 𝓝 ((0,0) : X × X),
      Commute (G t x (tiltCovector pq.1) (tiltCovector pq.1))
              (G s y (tiltCovector pq.2) (tiltCovector pq.2)) := by
  filter_upwards [slopeTime_frame_realizes hxy c.horizontal] with s hs
  filter_upwards [hs] with pq hpq
  obtain ⟨F, hF, hdom⟩ := hpq
  obtain ⟨r, hx, hy⟩ := c.tests x y hxy F ⟨hF.smooth, hF.periodic, hF.left, hdom⟩
  have he := (r.commute c.planck hxy).pow_pow 2 2
  unfold TiltUnit at hx hy
  rw [hx, hy, Commute.neg_left_iff, Commute.neg_right_iff, r.base] at he
  change Commute (G (F x) x (tiltCovector (slope F x)) (tiltCovector (slope F x)))
      (G (F y) y (tiltCovector (slope F y)) (tiltCovector (slope F y))) at he
  rwa [hF.left, hF.right, slope_eq hF.slope_left, slope_eq hF.slope_right] at he

theorem near (c : Compressed f t h G) (hxy : SlopeSeparated x y) :
    ∀ᶠ s in 𝓝 t, ∀ u v w z, Commute (G t x u v) (G s y w z) := by
  filter_upwards [c.contractions hxy, c.symmetric y] with s hs hsym
  rw [nhds_prod_eq] at hs
  intro u v w z
  apply tilt_polarize (c.symmetric x).self_of_nhds
  filter_upwards [hs.curry] with p hp
  apply Commute.symm
  apply tilt_polarize hsym
  exact hp.mono fun _ hq => hq.symm

theorem dense_inverse (c : Compressed f t h G) : DenseReads (inverseReads G) t := by
  apply DenseReads.of_periodic
  intro i j x y hxy
  exact (c.near hxy).mono fun _ he => tilt_entries_commute he i.1 i.2 j.1 j.2

theorem dense_metric {g : ℝ → X → Block E} (c : Compressed f t h G)
    (hg : LocalInverse G g t) : DenseReads (metricReads g) t := by
  apply DenseReads.of_periodic
  intro i j x y hxy
  have hx := (hg x).self_of_nhds
  filter_upwards [c.near hxy, hg y] with s he hy
  letI : Invertible (tiltMatrix (G t x)) := ⟨g t x, hx.1, hx.2⟩
  letI : Invertible (tiltMatrix (G s y)) := ⟨g s y, hy.1, hy.2⟩
  exact tilt_inverses_commute (tilt_entries_commute he) i.1 i.2 j.1 j.2

end Compressed
#print axioms Compressed.contractions
#print axioms Compressed.near
#print axioms Compressed.dense_inverse
#print axioms Compressed.dense_metric
end ADM.Slice.Pair
