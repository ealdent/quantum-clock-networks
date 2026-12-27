import Formal.ClockEventLag

/-!
Express the sum over shuffled binary experiments
in terms of the original offset guessing score.
Each input may have its own asymmetric error pattern.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (r : Y → ℂ) (h : weight r = 1)
variable (M : ZMod d → Operator (Space d X × Y)) (ε : ℝ) (b : 0 ≤ ε)
variable (n : ∑ i, M i = 1)
variable (S : Finset (ZMod d))
local notation "ρ" => fraction d S.card
def term (π : Shuffle d) (q : Choice d) :=
  centered (answers (rename S π)) ρ q * answer L r M (rename S π) q

theorem mixed (q : Choice d) :
    ∑ π, term L r M S π q = ∑ j, covariance S (lag q) j * outcome L (M j) r q := by
  simp only [term,centered,answers,renamed,lag_sum,mul_sum,covariance,sum_mul,mul_assoc]
  exact sum_comm

include n h in
theorem per_input (q : Choice d) :
    ((d:ℝ)-1)*(∑ π, term L r M S π q) =
      reps d * spread ρ * (d*outcome L (M (lag q)) r q-1) := by
  rw [mixed]
  exact shuffled S (lag q) _ (normal L r h M n q)

include n h in
theorem weighted_sum :
    ((d:ℝ)-1) * (∑ π, ∑ q, term L r M S π q) =
      reps d * spread ρ * ((d:ℝ)^2 * (d * score L r M - 1)) := by
  rw [sum_comm,mul_sum]
  simp only [per_input L r h M n S,← mul_sum,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,all_real,mul_one,score]
  have j := pos_d (d:=d)
  field_simp

include n h in
theorem average (w : 0 < spread ρ) :
    ((d:ℝ)-1) * (∑ π, bias (answers (rename S π)) ρ (answer L r M (rename S π))) =
      reps d * (d * score L r M - 1) := by
  simp only [bias,← sum_div,← mul_div_assoc]
  change ((d:ℝ)-1) * (∑ π, ∑ q, term L r M S π q) / ((d:ℝ)^2*spread ρ) = _
  rw [weighted_sum L r h M n]
  have j := pos_d (d:=d)
  field_simp

end ClockNetwork.Event
