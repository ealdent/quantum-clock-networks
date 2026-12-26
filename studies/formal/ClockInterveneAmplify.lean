import Formal.ClockInterveneNoGain
import Formal.ClockInterveneActivation

/-! Exactly the finite collective transitions giving any strict advantage allow an arbitrarily reliable decision. The size of an individual comparison block stays fixed as the required error decreases. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
open Collective
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (J : Laws A B C D)
variable {ρ : Table (A × B)} {τ : Table (C × D)}

theorem dichotomy (s : State ρ) (u : State τ) :
    shared J ρ τ ↔
      ∃ k : ℕ, 0 < k ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m n : ℕ) (t : ℝ) (T : Schedule (repeatLaw J k)),
        1 < m ∧ 0 < n ∧ ceiling m < ε ∧
        let model := predicted (repeatLaw J k) (power k ρ) (power k τ) t T m n
        1 - ε < score difference model model := by
  rw [activation J s u]
  exact exists_congr fun k => and_congr_right fun _ =>
    score_test _ (power_state s k) (power_state u k)

theorem all_sizes (h : ¬ shared J ρ τ) (u : State τ) (k : ℕ)
    (t : ℝ) (T : Schedule (repeatLaw J k)) (m n : ℕ) :
    let J' := repeatLaw J k
    predicted J' (cut J'.clocks (power k ρ)) (cut J'.meters (power k τ)) t T m n =
      predicted J' (power k ρ) (power k τ) t T m n :=
  simulated _ (fun z => h (shared_of_active J u k z)) _ _ _ _
end Decision

end ClockNetwork.Intervene.Visibility
