import Frontiers.path_capacity.extensions.Cosine

/-! Logarithm enclosures by reduction to a point close to one. Bounds
on the Taylor remainder are explicit even for negative arguments. -/
namespace PathCode
open Real Finset
noncomputable section

def poly (x : ℝ) (m : ℕ) := ∑ i ∈ range m, x^(i+1) / ((i:ℝ)+1)
def tail (x : ℝ) (m : ℕ) := |x|^(m+1) / (1-|x|)

theorem log_est {a : ℝ} (n m : ℕ) (ha : 0 < a)
    (hx : |1 - 2^n * a| < 1) :
    |poly (1-2^n*a) m + (n * log 2 + log a)| ≤ tail (1-2^n*a) m := by
  have h := Real.abs_log_sub_add_sum_range_le hx m
  rw [sub_sub_cancel,Real.log_mul (by positivity) ha.ne',Real.log_pow] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem two_log : 0.693147180559945 ≤ log 2 ∧ log 2 ≤ 0.693147180559946 := by
  have z := Real.abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by norm_num) 53
  rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num,Real.log_inv] at z
  obtain ⟨a,b⟩ := abs_le.mp z
  norm_num [Finset.sum_range_succ] at a b
  constructor <;> linarith

theorem bound_up {a b : ℝ} (n m : ℕ) (ha : 0 < a)
    (hx : |1 - 2^n * a| < 1)
    (ok : tail (1-2^n*a) m - poly (1-2^n*a) m - n * 0.693147180559945 ≤ b) :
    log a ≤ b := by
  have u := (abs_le.mp (log_est n m ha hx)).2
  have l := mul_le_mul_of_nonneg_left two_log.1 (Nat.cast_nonneg (α:=ℝ) n)
  linarith

theorem bound_down {a b : ℝ} (n m : ℕ) (ha : 0 < a)
    (hx : |1 - 2^n * a| < 1)
    (ok : b ≤ -tail (1-2^n*a) m - poly (1-2^n*a) m - n * 0.693147180559946) :
    b ≤ log a := by
  have u := (abs_le.mp (log_est n m ha hx)).1
  have l := mul_le_mul_of_nonneg_left two_log.2 (Nat.cast_nonneg (α:=ℝ) n)
  linarith

end
end PathCode
