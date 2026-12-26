import Formal.ClockInterveneFrontierDecision

/-! Exact two- and six-level results, including the optimal equal-prior risk after optimizing the individual energy spacings as well as the decision rule. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
theorem value {a b n : ℕ} (p : n < a) (q : n < b) :
    risk (ladder a b) (inverse n) =
    (inverse n + (((n:ℝ)+1)^2 - 1)/(3*a*b))/2 := by
  rw [risk,exact_curve p q]
  ring

theorem two : selected 2 2 1 ∧ inverse 1 = 1/2 ∧
    curve (ladder 2 2) (inverse 1) = 3/4 ∧ risk (ladder 2 2) (inverse 1) = 3/8 := by
  rw [value (show 1 < 2 by decide) (show 1 < 2 by decide),
    exact_curve (show 1 < 2 by decide) (show 1 < 2 by decide)]
  norm_num [selected,inverse,slope]

theorem six : selected 6 6 3 ∧ inverse 3 = 1/4 ∧
    curve (ladder 6 6) (inverse 3) = 31/36 ∧ risk (ladder 6 6) (inverse 3) = 7/36 := by
  rw [value (show 3 < 6 by decide) (show 3 < 6 by decide),
    exact_curve (show 3 < 6 by decide) (show 3 < 6 by decide)]
  norm_num [selected,inverse,slope]

theorem six_optimal :
    (∀ R, allowed (step 6) (step 6) R → 29/36 ≤ 1-lossAgainst (policy 6 6 (1/4)) R) ∧
    ∀ h k : Fin 6 → ℝ, StrictMono h → StrictMono k →
    ∀ f, process (first (sumLaw h k)) f →
      ∃ R, allowed h k R ∧ 1-lossAgainst f R ≤ 29/36 := by
  have e := six.2.2.2
  constructor
  · intro R a
    rw [← six.2.1]
    linarith [reliable _ _ 3 a]
  intro h k p q f u
  obtain ⟨i,a,b⟩ := limit p q six.1 u
  exact ⟨_,a,by linarith⟩
end Frontier

end ClockNetwork.Intervene.Visibility
