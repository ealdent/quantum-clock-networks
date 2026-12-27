import Formal.ClockOnsetDifference

/-!
Error from k samples when predicting the sample with index m.
The bound depends only on the number of terms and steps,
without a separation condition on the frequencies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

def gain : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _+1, 0 => 1
  | k+1, m+1 => if m < k then 1 else gain (k+1) m + 2 * gain k m

theorem known {k m : ℕ} (h : m < k) : gain k m = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    cases m with
    | zero => exact gain.eq_2 _
    | succ j => rw [gain,if_pos (by omega)]

theorem next (k : ℕ) : gain k k = 2^k - 1 := by
  induction k with
  | zero => simp [gain]
  | succ k ih =>
    rw [gain,if_neg (by omega),known (Nat.lt_succ_self k),ih,pow_succ]
    ring

theorem nonneg (k m : ℕ) : 0 ≤ gain k m := by
  induction m generalizing k with
  | zero => cases k <;> simp [gain]
  | succ m ih =>
    cases k with
    | zero => simp [gain]
    | succ k =>
      rw [gain]
      split
      · exact zero_le_one
      exact add_nonneg (ih _) (mul_nonneg (by norm_num) (ih _))

end ClockNetwork.Onset
