import Sinesum

/- **A sum of turning terms can be read from its totals, if no term turns too fast.** Take a term that turns at the speed `v`, and its total over the times from `-x` to `x` (`sweep v x`). There are numbers `weight H n` such that the totals for the times `n * tick H`, taken with these numbers, add up to one for every speed `v` between `-H` and `H`, up to a small error (`few_readings`). The numbers depend on `H` only. All of them together are at most `20 H` (`weight_sum`), and with the times they are at most `15` (`weight_count`). So the value of a sum of such terms at one time is known from its totals, whatever the speeds are and however many there are. -/
namespace Speedlimit
open Real (pi_pos)
open OneTime (turn)
open Sinesum

local notation "π" => Real.pi

section readings

/-- The time between two readings. -/
noncomputable def tick (H : ℝ) : ℝ := π / (4 * H)

theorem tick_pos {H : ℝ} (H0 : 0 < H) : 0 < tick H := div_pos pi_pos (by positivity)

/-- The number that belongs to the time `(n + 1) * tick H`. -/
noncomputable def weight (H : ℝ) (n : ℕ) : ℝ := 64 * H / π ^ 3 * share n

/-- The total of a term that turns at the speed `v`, up to the time `t`. -/
noncomputable def total (v t : ℝ) : ℂ := if v = 0 then (t : ℂ) else (turn (v * t) - 1) / (Complex.I * v)

theorem total_moves (v t : ℝ) : HasDerivAt (total v) (turn (v * t)) t := by
  by_cases h : v = 0
  · subst h
    have e : total 0 = fun t : ℝ => (t : ℂ) := funext fun t => if_pos rfl
    rw [e, zero_mul, show turn 0 = 1 by simp [turn]]
    exact Complex.ofRealCLM.hasDerivAt (x := t)
  · have e : total v = fun t : ℝ => (turn (v * t) - 1) / (Complex.I * v) := funext fun t => if_neg h
    have n : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h)
    rw [e]
    refine (((Anyroom.turn_moves v t).sub_const 1).div_const _).congr_deriv ?_
    rw [mul_div_right_comm, div_self n, one_mul]

/-- The total over the times from `-x` to `x`. -/
noncomputable def sweep (v x : ℝ) : ℂ := total v x - total v (-x)

theorem sweep_zero (x : ℝ) : sweep 0 x = ((2 * x : ℝ) : ℂ) := by
  rw [sweep, total, total, if_pos rfl, if_pos rfl]; push_cast; ring

theorem sweep_sin {v : ℝ} (h : v ≠ 0) (x : ℝ) : sweep v x = ((2 * Real.sin (v * x) / v : ℝ) : ℂ) := by
  have n : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have e : turn (v * x) - turn (v * -x) = 2 * Complex.I * (Real.sin (v * x) : ℂ) := by
    rw [turn, turn, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [mul_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [sweep, total, total, if_neg h, if_neg h, ← sub_div, sub_sub_sub_cancel_right, e]
  push_cast
  field_simp [Complex.I_ne_zero]

/-- The numbers together are at most `20 H`. -/
theorem weight_sum {H : ℝ} (H0 : 0 < H) (N : ℕ) : ∑ n ∈ Finset.range N, |weight H n| ≤ 20 * H := by
  have P := Real.pi_gt_three
  have each : ∀ n : ℕ, |weight H n| ≤ 256 * H / π ^ 3 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n => by
    rw [weight, abs_mul, abs_of_pos (by positivity : 0 < 64 * H / π ^ 3)]
    have one : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have s : |share n| ≤ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := (share_small n).trans (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one (by norm_num)))
    refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum fun n _ => each n).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (squares N) (by positivity)).trans ?_
  have p3 : (27 : ℝ) ≤ π ^ 3 := by nlinarith [mul_pos (sub_pos.mpr P) (sub_pos.mpr P)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- With the times they are at most `15` together, whatever `H` is. -/
theorem weight_count {H : ℝ} (H0 : 0 < H) (N : ℕ) : ∑ n ∈ Finset.range N, |weight H n| * ((n + 1 : ℕ) * tick H) ≤ 15 := by
  have P := Real.pi_gt_three
  have each : ∀ n : ℕ, |weight H n| * ((n + 1 : ℕ) * tick H) ≤ 64 / π ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := fun n => by
    rw [weight, abs_mul, abs_of_pos (by positivity : 0 < 64 * H / π ^ 3), tick]
    have c : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    have m := mul_le_mul_of_nonneg_left (share_small n) (show 0 ≤ 64 * H / π ^ 3 * ((n + 1 : ℕ) * (π / (4 * H))) by positivity)
    refine (le_of_eq (by ring)).trans (m.trans (le_of_eq ?_))
    field_simp
  refine (Finset.sum_le_sum fun n _ => each n).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (squares N) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The totals of a turning term give back one**, up to an error that goes away with the number of readings. This holds for every speed up to `H`. The numbers and the error do not depend on the speed. -/
theorem reading {H : ℝ} (H0 : 0 < H) (N : ℕ) {v : ℝ} (hv : |v| ≤ H) : ‖1 - ∑ n ∈ Finset.range N, (weight H n : ℂ) * sweep v ((n + 1 : ℕ) * tick H)‖ ≤ 15 / (N + 1 / 2) := by
  have P := Real.pi_gt_three
  have M0 : (0 : ℝ) < N + 1 / 2 := by positivity
  have num : 32 / π ^ 2 * (4 / (N + 1 / 2)) ≤ 15 / ((N : ℝ) + 1 / 2) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ M0.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  by_cases h : v = 0
  · subst h
    have k := flat N (u := 0) (by rw [abs_zero]; positivity)
    have e : 1 - ∑ n ∈ Finset.range N, (weight H n : ℂ) * sweep 0 ((n + 1 : ℕ) * tick H) = ((-(32 / π ^ 2 * (∑ n ∈ Finset.range N, share n * ((n + 1 : ℕ) * Real.cos ((n + 1 : ℕ) * 0)) - π ^ 2 / 32)) : ℝ) : ℂ) := by
      simp only [sweep_zero, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      rw [mul_sub, Finset.mul_sum, show 32 / π ^ 2 * (π ^ 2 / 32) = 1 by field_simp, neg_sub]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_zero, Real.cos_zero, weight, tick]
      field_simp
      ring
    rw [e, Complex.norm_real, norm_neg, norm_mul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left k (by positivity)).trans num
  · have v0 : 0 < |v| := abs_pos.mpr h
    have small : |tick H * v| ≤ π / 4 := by
      rw [abs_mul, abs_of_pos (tick_pos H0), tick, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have k := line N small
    have e : 1 - ∑ n ∈ Finset.range N, (weight H n : ℂ) * sweep v ((n + 1 : ℕ) * tick H) = ((-(128 * H / (π ^ 3 * v) * (∑ n ∈ Finset.range N, share n * Real.sin ((n + 1 : ℕ) * (tick H * v)) - π ^ 2 / 32 * (tick H * v))) : ℝ) : ℂ) := by
      simp only [sweep_sin h, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      congr 1
      rw [mul_sub, Finset.mul_sum, show 128 * H / (π ^ 3 * v) * (π ^ 2 / 32 * (tick H * v)) = 1 by rw [tick]; field_simp; norm_num, neg_sub]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [weight, show v * ((n + 1 : ℕ) * tick H) = (n + 1 : ℕ) * (tick H * v) by ring]
      field_simp
      ring
    rw [e, Complex.norm_real, norm_neg, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 128 * H), abs_mul, abs_of_pos (by positivity : 0 < π ^ 3), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left k (by positivity)).trans (le_trans (le_of_eq ?_) num)
    rw [abs_mul, abs_of_pos (tick_pos H0), tick]
    field_simp
    norm_num

/-- **Finitely many readings are enough**, up to any error. Their number does not depend on the speed. -/
theorem few_readings {H : ℝ} (H0 : 0 < H) {δ : ℝ} (δ0 : 0 < δ) : ∃ N : ℕ, ∀ v : ℝ, |v| ≤ H → ‖1 - ∑ n ∈ Finset.range N, (weight H n : ℂ) * sweep v ((n + 1 : ℕ) * tick H)‖ ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (15 / δ)
  refine ⟨N, fun v hv => (reading H0 N hv).trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ δ0] at hN
  nlinarith

end readings

#print axioms tick_pos
#print axioms total_moves
#print axioms sweep_zero
#print axioms sweep_sin
#print axioms weight_sum
#print axioms weight_count
#print axioms reading
#print axioms few_readings
end Speedlimit
