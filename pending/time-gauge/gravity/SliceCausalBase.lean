import SlicePair
import SliceCone

/-! # A common graph law from the seven-lapse tests -/
noncomputable section
namespace ADM.Slice
open Filter Set Pair
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {G : Pair.Field E} {g : ℝ → X → Block E} {f : Frame} {t s h : ℝ}

/-- Algebraic conditions on one slice of the marked cell. -/
structure OnBox (G : Pair.Field E) (g : ℝ → X → Block E) (s : ℝ) : Prop where
  symmetric : ∀ x ∈ slopeBox, ∀ u v, G s x u v = G s x v u
  inverse : ∀ x ∈ slopeBox, g s x * tiltMatrix (G s x) = 1 ∧ tiltMatrix (G s x) * g s x = 1

/-- The geometric input is localized to one marked box and one initial time.
There is no time or spatial regularity hypothesis on the operator field. -/
structure GraphLaw (f : Frame) (t : ℝ) (G : Pair.Field E) : Prop where
  horizontal : ∀ z ∈ slopeBox, jet (fun w : X => (t,w)) z ∈ f.dom
  contract : ∀ x ∈ slopeBox, ∀ y ∈ slopeBox, SlopeSeparated x y →
    ∀ F, Admissible f t F x y →
      Commute (G (F x) x (tiltCovector (slope F x)) (tiltCovector (slope F x)))
        (G (F y) y (tiltCovector (slope F y)) (tiltCovector (slope F y)))

private theorem unit_cross {M N : TiltMetric (Op E)} {p q : X} {n m : TiltIndex → Op E}
    (hn : TiltUnit M p n) (hm : TiltUnit N q m)
    (hc : Commute (tiltBeta p n) (tiltBeta q m)) :
    Commute (M (tiltCovector p) (tiltCovector p)) (N (tiltCovector q) (tiltCovector q)) := by
  have he := hc.pow_pow 2 2
  unfold TiltUnit at hn hm
  rwa [hn, hm, Commute.neg_left_iff, Commute.neg_right_iff] at he

theorem Pair.Covers.graphLaw (c : Covers f t h G) : GraphLaw f t G := by
  refine ⟨fun z _ => c.horizontal z, ?_⟩
  intro x _ y _ hxy F hF
  obtain ⟨r,hx,hy⟩ := c.tests x y hxy F hF
  unfold Tests.UnitAt at hx hy
  rw [r.base] at hx hy
  exact unit_cross (n := r.n r.o x) (m := r.n r.o y) hx hy
    (tiltBeta_commute (r.commute c.planck hxy) _ _)

theorem Pair.Compressed.graphLaw (c : Compressed f t h G) : GraphLaw f t G := by
  refine ⟨fun z _ => c.horizontal z, ?_⟩
  intro x _ y _ hxy F hF
  obtain ⟨r,hx,hy⟩ := c.tests x y hxy F hF
  rw [r.base] at hx hy
  exact unit_cross hx hy (r.commute c.planck hxy)

/-- All inverse components commute outside a time cone, using only symmetry
at the selected events. The radius coefficient is independent of the second time. -/
theorem GraphLaw.cone (c : GraphLaw f t G) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℝ, ∀ x ∈ slopeBox, ∀ y ∈ slopeBox,
      A * |s-t| < ConeGraph.gap x y →
      (∀ u v, G t x u v = G t x v u) → (∀ u v, G s y u v = G s y v u) →
      ∀ u v w z, Commute (G t x u v) (G s y w z) := by
  obtain ⟨A,hA,ha⟩ := ConeGraph.compact (K := slopeBox) isCompact_Icc c.horizontal
  refine ⟨A,hA,?_⟩
  intro r x hx y hy hgap hX hY u v w z
  have hxy := ConeGraph.separated (by positivity) hgap
  have hc : ∀ᶠ pq in 𝓝 ((0,0) : X × X),
      Commute (G t x (tiltCovector pq.1) (tiltCovector pq.1))
              (G r y (tiltCovector pq.2) (tiltCovector pq.2)) := by
    filter_upwards [ha x y r hgap] with pq hpq
    obtain ⟨F,hF,hdom⟩ := hpq
    have htest := c.contract x hx y hy hxy F ⟨hF.smooth,hF.periodic,hF.left,
      by rwa [insert_eq_of_mem hy,insert_eq_of_mem hx]⟩
    rwa [hF.left,hF.right,slope_eq hF.slope_left,slope_eq hF.slope_right] at htest
  rw [nhds_prod_eq] at hc
  apply tilt_polarize hX
  filter_upwards [hc.curry] with p hp
  apply Commute.symm
  apply tilt_polarize hY
  exact hp.mono fun _ hq => hq.symm

/-- Extend the same event-pair commutation to the two-sided inverse matrices.
No entries at a single point have to commute with one another. -/
theorem OnBox.joint (ht : OnBox G g t) (hs : OnBox G g s) {x y : X}
    (hx : x ∈ slopeBox) (hy : y ∈ slopeBox)
    (hcross : ∀ u v w z, Commute (G t x u v) (G s y w z)) :
    ∀ i j, Commute (jointReads G g i t x) (jointReads G g j s y) := by
  have he := tilt_entries_commute hcross
  letI : Invertible (tiltMatrix (G t x)) := ⟨g t x,(ht.inverse x hx).1,(ht.inverse x hx).2⟩
  letI : Invertible (tiltMatrix (G s y)) := ⟨g s y,(hs.inverse y hy).1,(hs.inverse y hy).2⟩
  rintro (i | i) (j | j)
  · exact he i.1 i.2 j.1 j.2
  · exact (tilt_inverse_entry_commute (M := tiltMatrix (G s y))
      (fun a b => (he i.1 i.2 a b).symm) j.1 j.2).symm
  · exact tilt_inverse_entry_commute (M := tiltMatrix (G t x))
      (fun a b => he a b j.1 j.2) i.1 i.2
  · exact tilt_inverses_commute he i.1 i.2 j.1 j.2

#print axioms Pair.Covers.graphLaw
#print axioms Pair.Compressed.graphLaw
#print axioms GraphLaw.cone
#print axioms OnBox.joint
end ADM.Slice
