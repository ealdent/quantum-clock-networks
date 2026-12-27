import Formal.ClockMonitorDistinguish

/-!
The largest advantage of seeing completion occurs just
when the flag-aware detector first reaches its ceiling.
This allowance differs between the two questions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (b : ℝ)
def profit (d : ℕ) (b : ℝ) := limit d b true - limit d b false
def increase (b : ℝ) := width b true/5 - width b false/5
theorem gain_bound (r t : ℝ) (a : 0 ≤ r) (c : r ≤ 1) :
    min r t - min r (r*t) ≤ r * (1-r) := by
  rcases le_total r (r*t) with i|i
  · rw [min_eq_left i]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans
      (mul_nonneg a (sub_nonneg.mpr c))
  rw [min_eq_right i]
  rcases le_total r t with g|g
  · rw [min_eq_left g]
    linarith only [mul_le_mul_of_nonneg_left g a]
  rw [min_eq_right g]
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr c)]

include d2 in
theorem most :
    profit d b ≤ profit d (room d) ∧ profit d (room d) = room d / d / 5 := by
  have a := (room_pos d2).le
  have c : room d ≤ 1 := sub_le_self _ (by positivity)
  have e : profit d (room d) = room d / d / 5 := by
    simp only [profit,limit,if_true,Bool.false_eq_true,if_false,min_self,
      min_eq_right (mul_le_of_le_one_right a c)]
    unfold room
    ring
  refine ⟨?_,e⟩
  rw [e]
  have w := gain_bound _ b a c
  rw [show 1-room d = 1/(d:ℝ) by unfold room;ring,← mul_div_assoc,mul_one] at w
  simp only [profit,limit,if_true,Bool.false_eq_true,if_false]
  linarith only [w]

theorem binary_most : increase b ≤ increase (1/2) ∧ increase (1/2) = 1/10 := by
  norm_num [increase,width]
  rw [min_def,min_def]
  split_ifs <;> linarith

end ClockNetwork.Monitor
