import HJModeNumbers
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # A convergent generating function for the magnitude recurrence

Bound the radius from below and differentiate the power series in
that disk. The Cauchy product is justified by absolute summability.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open ADM.Gradient Filter
open scoped Topology NNReal ENNReal
set_option maxHeartbeats 600000

def coefficients : FormalMultilinearSeries ℝ ℝ ℝ := .ofScalars ℝ magnitude

def gen := coefficients.sum

theorem norm_mag (n : ℕ) : ‖magnitude n‖ ≤ 1 := by
  have hn : 0 ≤ magnitude n := le_trans (by positivity) (mag_bounds n).1
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (mag_bounds n).2

theorem radius_ge : 1 ≤ coefficients.radius := by
  rw [← ENNReal.coe_one]
  apply coefficients.le_radius_of_bound 1
  intro n
  simpa only [coefficients, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
    one_pow, mul_one] using norm_mag n

theorem gen_series : HasFPowerSeriesOnBall gen coefficients 0 1 :=
  (coefficients.hasFPowerSeriesOnBall (zero_lt_one.trans_le radius_ge)).mono zero_lt_one radius_ge

theorem gen_zero : gen 0 = 1 := by
  change FormalMultilinearSeries.ofScalarsSum magnitude (0:ℝ) = 1
  rw [FormalMultilinearSeries.ofScalarsSum_zero, mag_zero, one_smul]

variable {x : ℝ}

private theorem unit_ball (hx : ‖x‖ < 1) : x ∈ EMetric.ball (0:ℝ) 1 := by
  rwa [EMetric.mem_ball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]

theorem gen_deriv (hx : ‖x‖ < 1) : HasDerivAt gen (deriv gen x) x := by
  have hb := unit_ball hx
  rw [EMetric.mem_ball, edist_zero_eq_enorm] at hb
  have h := gen_series.hasFDerivAt hb
  rw [zero_add] at h
  exact h.differentiableAt.hasDerivAt

theorem gen_sum (hx : ‖x‖ < 1) : HasSum (fun n => magnitude n * x^n) (gen x) := by
  simpa only [coefficients, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add] using gen_series.hasSum (unit_ball hx)

theorem gen_abs (hx : ‖x‖ < 1) : Summable (fun n => ‖magnitude n * x^n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg x) hx)
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (by positivity) (norm_mag n)

theorem gen_deriv_sum (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1) * (magnitude (n+1) * x^(n+1))) (x * deriv gen x) := by
  have e := (ContinuousLinearMap.apply ℝ ℝ x).hasSum
    (gen_series.fderiv.hasSum (unit_ball hx))
  simpa only [ContinuousLinearMap.apply_apply, FormalMultilinearSeries.derivSeries_apply_diag,
    coefficients, FormalMultilinearSeries.ofScalars_apply_eq, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, zero_add, fderiv_eq_smul_deriv, smul_eq_mul] using e

private theorem next_term (n : ℕ) (x : ℝ) :
    2 * (((n:ℝ)+1) * (magnitude (n+1) * x^(n+1))) - magnitude (n+1) * x^(n+1) =
    x * ∑ i ∈ Finset.antidiagonal n, magnitude i.1 * x^i.1 * (magnitude i.2 * x^i.2) := by
  have hm : (2*(n:ℝ)+1) * magnitude (n+1) =
      ∑ i ∈ Finset.antidiagonal n, magnitude i.1 * magnitude i.2 := by
    rw [mag_succ, mul_div_cancel₀ _ (by positivity)]
  calc
    _ = x * (((2*(n:ℝ)+1) * magnitude (n+1)) * x^n) := by rw [pow_succ]; ring
    _ = _ := by
      rw [hm, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mem_antidiagonal.mp hi, pow_add]
      ring

theorem gen_equation (hx : ‖x‖ < 1) :
    2 * (x * deriv gen x) - (gen x - 1) = x * (gen x * gen x) := by
  have ht := (hasSum_nat_add_iff' 1).mpr (gen_sum hx)
  rw [Finset.sum_range_one, mag_zero, pow_zero, one_mul] at ht
  have e := ((gen_deriv_sum hx).mul_left 2).sub ht
  have a := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (gen_abs hx) (gen_abs hx)
  rw [(gen_sum hx).tsum_eq] at a
  rw [← e.tsum_eq, a, ← tsum_mul_left]
  exact tsum_congr fun n => next_term n x

#print axioms radius_ge
#print axioms gen_series
#print axioms gen_deriv_sum
#print axioms gen_abs
#print axioms gen_equation
end ADM.Quantum.HJ.Riccati
