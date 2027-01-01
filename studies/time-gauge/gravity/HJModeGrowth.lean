import HJModeNumbers

/-! # A mode test for convergence, with no common positive radius -/
noncomputable section
namespace ADM.Gradient
open Finset Filter
open scoped Topology
set_option maxHeartbeats 700000

def ratio (c : ℝ) (k : ℕ) := 16*(k:ℝ)^2 / c^2
def modeCoeff (c : ℝ) (k n : ℕ) :=
  (4*(k:ℝ)^2/c) * (-ratio c k)^n * magnitude n

variable (c : ℝ) (k : ℕ)

theorem modeCoeff_zero : modeCoeff c k 0 = 4*(k:ℝ)^2/c := by
  simp only [modeCoeff, mag_zero, pow_zero, mul_one]

theorem modeCoeff_succ (hc : c ≠ 0) (n : ℕ) :
    modeCoeff c k (n+1) = 2/(c * wt (n+1)) *
      ∑ i ∈ antidiagonal n, modeCoeff c k i.1 * modeCoeff c k i.2 := by
  have h : (∑ i ∈ antidiagonal n, modeCoeff c k i.1 * modeCoeff c k i.2) =
      ((4*(k:ℝ)^2/c)^2 * (-ratio c k)^n) *
      ∑ i ∈ antidiagonal n, magnitude i.1 * magnitude i.2 := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mem_antidiagonal.mp hi, pow_add, modeCoeff, modeCoeff]
    ring
  rw [h, modeCoeff, mag_succ, pow_succ (-ratio c k) n,
    show wt (n+1) = -((2*n+1:ℝ)/2) by rw [wt, Nat.cast_succ]; ring]
  have hp : (2*n+1:ℝ) ≠ 0 := by positivity
  generalize (-ratio c k)^n = b
  unfold ratio
  field_simp
  ring

theorem modeCoeff_ne (hc : c ≠ 0) (hk : 0 < k) (n : ℕ) : modeCoeff c k n ≠ 0 := by
  have h : 0 < magnitude n := lt_of_lt_of_le (by positivity) (mag_bounds n).1
  have hr : 0 < ratio c k := by unfold ratio; positivity
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (by positivity) hc)
    (pow_ne_zero _ (neg_ne_zero.mpr hr.ne'))) h.ne'

theorem term_abs (r : ℝ) (n : ℕ) :
    |r^(n+1) * modeCoeff c k n| = |r * (4*(k:ℝ)^2/c)| * (|r| * ratio c k)^n * magnitude n := by
  have h : 0 ≤ magnitude n := le_trans (by positivity) (mag_bounds n).1
  have hr : 0 ≤ ratio c k := by unfold ratio; positivity
  rw [modeCoeff, abs_mul, abs_pow, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_nonneg h,
    abs_of_nonneg hr, abs_mul, mul_pow, pow_succ]
  ring

theorem above (hc : c ≠ 0) (hk : 0 < k) (r : ℝ) (hr : r ≠ 0) (h : 2 ≤ |r| * ratio c k) :
    ¬ Tendsto (fun n : ℕ => r^(n+1) * modeCoeff c k n) atTop (𝓝 0) := by
  intro e
  let a := |r * (4*(k:ℝ)^2/c)|
  have ha : 0 < a := abs_pos.mpr (mul_ne_zero hr (div_ne_zero (by positivity) hc))
  obtain ⟨n,hn⟩ := (e.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < a by rwa [abs_zero]))).exists
  apply (not_le_of_gt hn)
  change a ≤ |r^(n+1) * modeCoeff c k n|
  rw [term_abs, mul_assoc]
  apply le_mul_of_one_le_right ha.le
  have hl : 1 ≤ (|r| * ratio c k * (1/2:ℝ))^n :=
    one_le_pow₀ (by linarith)
  rw [mul_pow] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (mag_bounds n).1
    (pow_nonneg (by linarith) _))

theorem high (hc : c ≠ 0) (r : ℝ) (hr : r ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ 2 ≤ |r| * ratio c k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*c^2 / |r|)
  have a : 0 < |r| := abs_pos.mpr hr
  replace hn := (div_lt_iff₀ a).mp hn
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (by positivity), Nat.cast_succ]
  apply hn.le.trans
  rw [mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) a.le

#print axioms modeCoeff_succ
#print axioms modeCoeff_ne
#print axioms term_abs
#print axioms above
#print axioms high
end ADM.Gradient
