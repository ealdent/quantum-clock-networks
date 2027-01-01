import HJModeGenerating
import HJRiccatiBoundary

/-! # The actual analytic germ of the mode recurrence

The rescaled series z² P(-z²) solves the Riccati equation and has
zero cubic data. The uniqueness theorem therefore identifies its
sum everywhere on the real open unit interval. Reflection supplies
the negative side without an analytic continuation assumption.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open ADM.Gradient Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 600000

open Set

def factor (z : ℝ) := gen (-(z^2))
def realMode (z : ℝ) := z^2 * factor z
def seriesMode (z : ℝ) := (realMode z : ℂ)

variable {z : ℝ}

theorem sq_norm (hz : |z| < 1) : ‖-(z^2)‖ < 1 := by
  rw [norm_neg, norm_pow, Real.norm_eq_abs]
  exact pow_lt_one₀ (abs_nonneg _) hz (by decide)

private theorem dSq (z : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*z) z := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using (hasDerivAt_id' z).fun_pow 2

theorem factor_deriv (hz : |z| < 1) :
    HasDerivAt factor (deriv gen (-(z^2)) * -(2*z)) z :=
  (gen_deriv (sq_norm hz)).comp z (dSq z).neg

theorem realMode_deriv (hz : |z| < 1) :
    HasDerivAt realMode (2*z*factor z + z^2 * (deriv gen (-(z^2)) * -(2*z))) z :=
  (dSq z).mul (factor_deriv hz)

theorem series_solves (hz : |z| < 1) : SolvesAt seriesMode z := by
  have e : 3 * realMode z -
      z * (2*z*factor z + z^2 * (deriv gen (-(z^2)) * -(2*z))) = z^2 + (realMode z)^2 := by
    unfold realMode factor
    linear_combination (-(z^2)) * gen_equation (sq_norm hz)
  have h := (realMode_deriv hz).ofReal_comp
  refine ⟨h.differentiableAt, ?_⟩
  unfold seriesMode
  rw [h.deriv]
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat] using congrArg Complex.ofReal e

theorem series_cubic : Tendsto (cubic seriesMode) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : HasDerivAt factor 0 (0:ℝ) := by
    simpa only [mul_zero, neg_zero] using factor_deriv (z := 0) (by simp)
  have t := ((hasDerivAt_iff_tendsto_slope.mp h0).mono_left (nhdsGT_le_nhdsNE 0)).ofReal
  rw [Complex.ofReal_zero] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn := Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < x from hx))
  have f0 : factor 0 = 1 := by simp [factor, gen_zero]
  rw [slope_def_field, f0, sub_zero, cubic, seriesMode, realMode,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]
  field_simp

theorem mode_eq_positive (hz : z ∈ Ioo (0:ℝ) 1) :
    u 0 z ≠ 0 ∧ seriesMode z = y 0 z := by
  apply unique_boundary isOpen_Ioo isPreconnected_Ioo (Ioo_mem_nhdsGT zero_lt_one)
    (fun _ hx => hx.1.ne') _ series_cubic z hz
  intro x hx
  exact series_solves (by rw [abs_of_pos hx.1]; exact hx.2)

theorem mode_eq (hz : |z| < 1) : seriesMode z = y 0 z := by
  rcases lt_trichotomy z 0 with hn | h0 | hp
  · have hn' : -z ∈ Ioo (0:ℝ) 1 :=
      ⟨neg_pos.mpr hn, by rwa [abs_of_neg hn] at hz⟩
    have e := (mode_eq_positive hn').2
    rw [even] at e
    simpa only [seriesMode, realMode, factor, neg_sq] using e
  · simp [h0, seriesMode, realMode]
  · exact (mode_eq_positive ⟨hp, by rwa [abs_of_pos hp] at hz⟩).2

theorem realMode_sum (hz : |z| < 1) :
    HasSum (fun n : ℕ => (-1:ℝ)^n * magnitude n * z^(2*(n+1))) (realMode z) := by
  refine ((gen_sum (sq_norm hz)).mul_left (z^2)).congr_fun ?_
  intro n
  rw [pow_mul, pow_succ, show -(z^2) = (-1) * z^2 by ring, mul_pow]
  ring

theorem mode_hasSum (hz : |z| < 1) :
    HasSum (fun n : ℕ => (-1:ℝ)^n * magnitude n * z^(2*(n+1)))
      (y 0 z).re := by
  rw [← mode_eq hz, seriesMode, Complex.ofReal_re]
  exact realMode_sum hz

theorem mode_tsum (hz : |z| < 1) :
    ((∑' n : ℕ, (-1:ℝ)^n * magnitude n * z^(2*(n+1))) : ℝ) = (y 0 z).re :=
  (mode_hasSum hz).tsum_eq

theorem mode_tsum_complex (hz : |z| < 1) :
    ((∑' n : ℕ, (-1:ℝ)^n * magnitude n * z^(2*(n+1)) : ℝ) : ℂ) = y 0 z := by
  rw [(realMode_sum hz).tsum_eq]
  exact mode_eq hz

theorem mode_closed (hz : |z| < 1) :
    HasSum (fun n : ℕ => (-1:ℝ)^n * magnitude n * z^(2*(n+1)))
      (z^2 * Real.cos z / (Real.cos z + z * Real.sin z)) := by
  have e : realMode z = z^2 * Real.cos z / (Real.cos z + z * Real.sin z) := by
    apply Complex.ofReal_injective
    change seriesMode z = _
    rw [mode_eq hz, y, u_formula, A]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_add, zero_mul, add_zero]
  rw [← e]
  exact realMode_sum hz

/-- Quantitative error after k terms. The coefficient bound is uniform
in the mode index while this estimate requires |z| < 1. -/
theorem mode_remainder (hz : |z| < 1) (k : ℕ) :
    |(∑ n ∈ Finset.range k, (-1:ℝ)^n * magnitude n * z^(2*(n+1))) - (y 0 z).re| ≤
      z^2 * (z^2)^k / (1-z^2) := by
  have h : z^2 < 1 := by
    simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z)] using sq_norm hz
  rw [← Real.norm_eq_abs]
  refine norm_sub_le_of_geometric_bound_of_hasSum h ?_ (mode_hasSum hz) k
  intro n
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    pow_mul, norm_pow, Real.norm_eq_abs (z^2), abs_of_nonneg (sq_nonneg z), pow_succ']
  exact mul_le_of_le_one_left (by positivity) (norm_mag n)

#print axioms mode_closed
#print axioms mode_remainder
#print axioms series_solves
#print axioms series_cubic
#print axioms mode_eq_positive
#print axioms mode_eq
#print axioms mode_hasSum
#print axioms mode_tsum
#print axioms mode_tsum_complex
end ADM.Quantum.HJ.Riccati
