import Frontiers.path_capacity.extensions.QubitOptimum

/-! One three-level source beats two different resource classes:
arbitrarily many qubit messages, and two messages in any finite dimension.
The comparison is of Holevo quantities in nats. -/
namespace PathQubit
open Real SignalRead PathCode Finset
noncomputable section

def gain (L : ℝ) := 3/10^13 + (far-cos (usable L))/8

theorem gain_bound {L : ℝ} (lo : length ≤ L) : 3/10^13 ≤ gain L := by
  have u := (angular (le_min lo length_range.2.le) (min_le_right _ _)).2
  unfold gain usable
  linarith

theorem needs_three {L : ℝ} (lo : length ≤ L) :
    ∃ x : SignalLab.Vectors 3 3, ∃ u : SignalLab.Units x, (∀ i a, (x i a).im = 0) ∧
      cost (pureSignals u) = usable L ∧ cost (pureSignals u) ≤ L ∧
      (∀ (m : ℕ) (T : Ensemble (m+1) (Fin 2)) (w : Fin (m+1) → ℝ) (h : ∀ i, 0 < w i),
        (∑ i, w i) = 1 → cost T ≤ L → T.chi h + gain L < (pureSignals u).chi prior_pos) ∧
      (∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble 2 E)
        (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i), (∑ i, p i) = 1 → cost R ≤ L →
        R.chi hp + gain L < (pureSignals u).chi prior_pos) := by
  have a : length ≤ usable L := le_min lo length_range.2.le
  have b : usable L ≤ π/2 := min_le_right _ _
  obtain ⟨x,u,r,_,l,h⟩ := construct a b
  have g : pairInfo (cos (usable L)) + gain L < (pureSignals u).chi prior_pos := by
    rw [h,gain,← add_assoc]
    exact persists (angular a b)
  refine ⟨x,u,r,l,l.trans_le (min_le_left _ _),?_,?_⟩
  · intro m T w v s t
    exact lt_of_le_of_lt (add_le_add_right (ceiling T v s t) _) g
  · intro E _ _ _ R p hp sp v
    exact lt_of_le_of_lt (add_le_add_right (pair_cap hp sp R v) _) g

end
end PathQubit
