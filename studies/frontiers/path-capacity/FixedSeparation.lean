import Frontiers.path_capacity.extensions.DialGram

/-! A fixed evolution law, unit time window, and strict separation
from every qubit path (arbitrary Borel prior) and every binary alphabet
in finite dimension. Information is Holevo information in nats. -/
namespace PathClock
open Real Matrix SignalInfo SignalRead PathMoments PathCode Finset Filter Topology
open scoped MatrixOrder ComplexOrder
noncomputable section

namespace Dial

def law : MeasureTheory.Measure Interval := tickets (dates 2) weights
instance : MeasureTheory.IsProbabilityMeasure law := probability _ positive sum

theorem exact : clock.source.information law = score := by
  refine (clock.source.finite_prior (dates 2) positive sum).trans ?_
  rw [clock.samples,pure_chi,
    SignalLab.gram_info,← basic.2.2,seriesEntropy_eq_vNEntropy basic.1 basic.2.1]
  exact SignalLab.congr_entropy data _ _

theorem interval : 1.0002996 < clock.source.information law / log 2 ∧
    clock.source.information law / log 2 < 1.0002999 := by
  have u := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [exact,lt_div_iff₀ u,div_lt_iff₀ u]
  exact bits

theorem gain : log 2 + 0.0002076 < clock.source.information law := by
  rw [exact]
  linarith [bits.1,two_log.1]

theorem separation {L : ℝ} (h : 3/2 ≤ L) :
    clock.source.budget L ∧
    (∀ (R : Source Interval 2) (μ : MeasureTheory.Measure Interval)
      [MeasureTheory.IsProbabilityMeasure μ], R.budget L →
        R.information μ + 0.0002076 < clock.source.information law) ∧
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
      (P : Ensemble 2 E) (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i),
      (∑ i, p i) = 1 → PathCode.cost P ≤ L →
        P.chi hp + 0.0002076 < clock.source.information law := by
  have b : pairInfo (cos (usable L)) ≤ log 2 := binEntropy_le_log_two
  refine ⟨(full_cost L).mpr h,?_,?_⟩
  · intro R μ _ k
    linarith [R.qubit μ k,gain]
  intro E _ _ _ P p hp sp l
  linarith [pair_cap hp sp P l,gain]

end Dial
end
end PathClock
