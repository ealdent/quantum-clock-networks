import Formal.ClockLampProfileCapacity

/-!
Set the relative weights of the two pools independently in
each bin. Their signed difference gives the prescribed value.
Their absolute contributions give a lower bound with full labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]

open LampFrame
variable (x y : A → ℝ) (l m : Draw J) (j : J)

def portion (i : A) := if 0 ≤ x i then l else m

def flux (s : ℝ) (i : A) := s * (portion x l m i).prob j * y i

theorem net (s : ℝ) :
    ∑ i, flux x y l m j s i = l.prob j * (s * high x y) + m.prob j * (s * low x y) := by
  rw [high,low,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold flux portion
  split <;> ring

theorem throughput (s : ℝ) {r : ℝ} (h : r ≤ s * high x y) (g : r ≤ -(s * low x y)) :
    (l.prob j+m.prob j)*r ≤ ∑ i, |flux x y l m j s i| := by
  calc
    _ ≤ l.prob j * (s * high x y) + m.prob j * (-(s * low x y)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h (l.positive j).le)
        (mul_le_mul_of_nonneg_left g (m.positive j).le)
    _ ≤ _ := by
      rw [high,low,mul_neg,← sub_eq_add_neg,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_le_sum
      intro i _
      unfold flux portion
      split
      · rw [mul_zero,mul_zero,sub_zero,mul_left_comm,← mul_assoc]
        exact le_abs_self _
      rw [mul_zero,mul_zero,zero_sub,mul_left_comm,← mul_assoc]
      exact neg_le_abs _

end ClockNetwork.LampProfile
