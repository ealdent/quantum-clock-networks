import Formal.ClockPoincare

/-!
Resistance of successive levels in a growing two-arm record.
One unit for the first site, then one over the number of parents.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle

def height : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 + ∑ i ∈ range k, (1:ℝ)/(i+1:ℕ)

theorem step {k : ℕ} (p : 0 < k) : height (k+1) = height k + 1/(k:ℝ) := by
  cases k with
  | zero => omega
  | succ i => rw [height,height,sum_range_succ,← add_assoc]

theorem height_one : height 1 = 1 := by simp [height]

theorem one_le {k : ℕ} (p : 0 < k) : 1 ≤ height k := by
  cases k with
  | zero => omega
  | succ i => rw [height]; exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem height_mono : Monotone height := by
  refine monotone_nat_of_le_succ ?_
  intro k
  by_cases p : k = 0
  · subst k; rw [height,height_one]; norm_num
  rw [step (by omega : 0 < k)]
  exact le_add_of_nonneg_right (by positivity)

theorem height_pos {k : ℕ} (p : 0 < k) : 0 < height k :=
  zero_lt_one.trans_le (one_le p)

def scale (n : ℕ) : ℝ := Circle.multiplicity n * height (n-1)

theorem scale_ge {n : ℕ} (p : 2 < n) : 1 ≤ scale n :=
  one_le_mul_of_one_le_of_one_le (multiplicity_ge _) (one_le (by omega))

theorem stair_cauchy (x y : ℂ) {a b : ℝ} (p : 0 < a) (h : 0 < b) :
    Complex.normSq (x+y) / (a + 1/b) ≤ Complex.normSq x / a + b * Complex.normSq y := by
  have k := split_sq x y a (1/b) p (by positivity)
  rw [one_div,div_inv_eq_mul,mul_comm (Complex.normSq y),← one_div,mul_comm (a+1/b)] at k
  exact (div_le_iff₀ (by positivity)).mpr k

end ClockNetwork.Layer
