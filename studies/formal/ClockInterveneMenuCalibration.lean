import Formal.ClockInterveneMenuKraus
import Formal.ClockInterveneMenuResolve

/-! Compute the bound directly from the recorded joint probabilities with two fresh internal choices. No independence of the initial switches is required. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
open Decision Decision.Internal
variable [Fintype A] [Fintype B] (H : A → ℝ) (K : B → ℝ)

def gap (u v : Panel H K → ℝ) : ℝ :=
  ∑ q : Button K, cellWeight q * ∑ p : Button H,
    cellWeight p * (u (p,q) - v (p,q))^2

omit [Fintype A] in
theorem weight_pos {H : A → ℝ} (p : Button H) : 0 < cellWeight p := by
  rw [cellWeight]
  split <;> norm_num

theorem gap_pos (u v : Panel H K → ℝ) : 0 ≤ gap H K u v :=
  sum_nonneg fun q _ => mul_nonneg (weight_pos q).le
    (sum_nonneg fun p _ => mul_nonneg (weight_pos p).le (sq_nonneg _))

def table (R : Table (A × B)) (button : Panel H K) := rate R button.1 button.2

variable [Nonempty A] [Nonempty B]

def tally (T : Table (Full H K)) (b : Panel H K) :=
  (experiment H K T (b,false,false) + experiment H K T (b,true,true)) / mass H K

theorem recovery (T : Table (Full H K)) : tally H K T = table H K (right T) := by
  funext ⟨p,q⟩
  rw [tally,hit_rate]
  exact mul_div_cancel_left₀ _ (lower H K).ne'

variable [Fintype O]
theorem from_records {R S : Table (Full H K)} (r : State R) (s : State S)
    {f : Policy (A × B) O} {E : List O → Table (A × B)} (h : localPolicy H K f)
    (g : ∀ pre, instrument (f pre)) (e : ∀ pre, Binary (E pre))
    (k : ∀ pre, accessible H K (E pre)) (n : ℕ) :
    |(run f E n [] (right R)).re - (run f E n [] (right S)).re| ≤
      Real.sqrt (Fintype.card (A × B) * gap H K (tally H K R) (tally H K S)) := by
  rw [recovery,recovery]
  exact adaptive (right_state r) (right_state s) h g e k n
end Menu

end ClockNetwork.Intervene.Visibility
