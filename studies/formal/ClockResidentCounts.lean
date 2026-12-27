import Formal.ClockResidentFixed
import Mathlib.Data.Nat.Choose.Basic

/-! A finite binomial decision rule. All repetitions are separate
assumptions about available specimens. Certify the two tails by
integer arithmetic, rounding the two factors outwards separately. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset

/-- Probability of strictly fewer than k successes in the binomial model. -/
def lower (n k : ℕ) (p : ℝ) :=
  ∑ j ∈ range k, (n.choose j : ℝ) * p^j * (1-p)^(n-j)

def numerator (n a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => numerator n a b k +
      n.factorial / (k.factorial * (n-k).factorial) * a^k * b^(n-k)

theorem integer_bound {n a b d k : ℕ} {p : ℝ} (hk : k ≤ n + 1)
    (hp : 0 ≤ p) (hu : p ≤ 1) (ha : d*p ≤ a) (hb : d*(1-p) ≤ b) :
    (d:ℝ)^n * lower n k p ≤ (numerator n a b k : ℝ) := by
  induction k with
  | zero => simp [lower,numerator]
  | succ j ih =>
    have hj : j ≤ n := by omega
    rw [lower,Finset.sum_range_succ,mul_add,numerator,Nat.cast_add,
      ← Nat.choose_eq_factorial_div_factorial hj]
    refine add_le_add (ih (by omega)) ?_
    push_cast
    calc
      _ = (n.choose j:ℝ)*(d*p)^j*(d*(1-p))^(n-j) := by
        rw [mul_pow,mul_pow]
        conv_lhs => lhs; rw [← Nat.add_sub_of_le hj,pow_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul _ (pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) hb _)
          (pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hu)) _) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) (by positivity)

theorem five_percent {n a b d k : ℕ} {p : ℝ} (hk : k ≤ n + 1) (hd : 0 < d)
    (hp : 0 ≤ p) (hu : p ≤ 1) (ha : d*p ≤ a) (hb : d*(1-p) ≤ b)
    (h : 20 * numerator n a b k < d^n) : lower n k p < 1/20 := by
  have t := integer_bound hk hp hu ha hb
  have j : 20*(numerator n a b k:ℝ) < (d:ℝ)^n := by exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (d:ℝ)^n)
  linarith

set_option maxRecDepth 2048 in
theorem first_count : 20 * numerator 194 1 1 86 < 2^194 := by
  decide +kernel

set_option maxRecDepth 2048 in
theorem second_count : 20 * numerator 194 61786 38215 109 < 100000^194 := by
  decide +kernel

/-- Choose the coherent ground model on at least 109 plus outcomes
among 194. The first probability counts at most 85 minuses under the
paired model. The second counts at most 108 pluses in the ground model. -/
theorem decision (i : Fin 6) :
    lower 194 86 (1/2) < 1/20 ∧ lower 194 109 (single i) < 1/20 := by
  constructor
  · apply five_percent (h := first_count) <;> norm_num
  · obtain ⟨h,k⟩ := six i
    apply five_percent (h := second_count) <;> norm_num <;> linarith

/-- In the balanced three-word test, the event of missing every
rejection across independent specimens has this product probability. -/
theorem all_clear {r : ℝ} (hr : 1/6 ≤ r) (hu : r ≤ 1) :
    (1-r)^17 < 1/20 ∧ (1-(1/6:ℝ))^16 ≥ 1/20 ∧
    (1-(1/3:ℝ))^8 < 1/20 ∧ (1-(1/3:ℝ))^7 ≥ 1/20 := by
  refine ⟨lt_of_le_of_lt (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (sub_le_sub_left hr 1) 17) ?_,?_,?_,?_⟩ <;> norm_num

end ClockNetwork.Resident.Ring.Parity
