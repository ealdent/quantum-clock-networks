import Formal.ClockFlagHidden

/-!
Guess a uniform first setting from the final flag and
pointer. Use labels relative to the second dial's preferred
value, so a correct guess of j means that x = j + y.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (Q : Meter d (Window d)) (η : ℝ)
def chance := (∑ i, distribution Q η i i)/d

theorem chance_eq :
    chance Q η = (4-η^2 + Witness.score Q (tag η))/(5*d) := by
  have h : ∑ k, expect Q k (idle d) = 1 := by
    simp only [expect,← Complex.re_sum,Q.total,dot_self,Complex.ofReal_re,idle_unit]
  rw [chance]
  simp only [distribution,← sum_div,sum_add_distrib,← mul_sum,h]
  rw [Witness.score]
  unfold expect
  ring

variable (A B : Family (ZMod d) X) (y : ZMod d)
def guess (b : ℝ) :=
  (∑ j, observe Q η (prepare A B (Meter.ket (j+y)) (biased y b)) j)/d

theorem interpolates {b : ℝ} (h : 0 ≤ b) (s : b ≤ 1) :
    guess Q η A B y b = (1-b)/d + b*chance Q η := by
  simp only [guess,biased_report A B Q η _ _ _ h s,add_sub_cancel_right,
    sum_add_distrib,← mul_sum,normalized,chance]
  ring

theorem no_information : guess Q η A B y 0 = 1/d := by
  rw [interpolates Q η A B y le_rfl zero_le_one]
  ring

end ClockNetwork.Flag
