import Frontiers.path_capacity.extensions.PathEquivalence
import Frontiers.path_capacity.extensions.ContinuousQubit

/-! One continuous three-level source, with three pure readings,
beats all qubit paths and all pairs in any finite dimension. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

def ternary : Measure Interval := tickets (dates 2) PathCode.prior
instance : IsProbabilityMeasure ternary := probability _ prior_pos prior_one

theorem three_levels {L : ℝ} (lo : PathCode.length ≤ L) :
    ∃ R : Source Interval 3,
      R.budget L ∧ (∀ v, R.budget v ↔ usable L ≤ v) ∧
      (∀ i : Fin 3, R.entropy (dates 2 i) = 0) ∧
      R.information ternary = pathInfo (cos (usable L)) ∧
      (∀ (Q : Source Interval 2) (μ : Measure Interval) [IsProbabilityMeasure μ],
        Q.budget L → Q.information μ + gain L < R.information ternary) ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (P : Ensemble 2 E)
        (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i), (∑ i, p i) = 1 → PathCode.cost P ≤ L →
        P.chi hp + gain L < R.information ternary := by
  have a : PathCode.length ≤ usable L := le_min lo length_range.2.le
  have b : usable L ≤ π/2 := min_le_right _ _
  obtain ⟨x,u,_,_,l,h⟩ := PathCode.construct a b
  obtain ⟨R,s,k,v⟩ := insert_list (n:=2) (pureSignals u) prior_pos prior_one
  rw [l] at k
  have w : R.information ternary = pathInfo (cos (usable L)) := v.trans h
  refine ⟨R,(k L).mpr (min_le_left _ _),k,?_,w,?_,?_⟩
  · intro i
    change vNEntropy ((R.sample (dates 2)).ps i).isHermitian = 0
    rw [s,ray_zero u]
  · intro Q μ _ t
    rw [w]
    exact Q.beats μ lo t
  · intro E _ _ _ P p hp sp t
    rw [w,gain,← add_assoc]
    exact lt_of_le_of_lt (add_le_add (add_le_add (pair_cap hp sp P t) le_rfl) le_rfl)
      (persists (angular a b))

end
end PathMoments
