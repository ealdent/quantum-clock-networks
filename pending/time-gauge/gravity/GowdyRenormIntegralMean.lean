import GowdyRenormIntegral
import GowdyRenormLimit

/-!
# Renormalized mean on an arbitrary positive interval

This is an estimate on the exact integrated form. The absolute sum of
the time-integrated absolute errors is finite, allowing the renormalized
mean to be integrated term by term.
-/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set MeasureTheory
open UV (freq freq_pos freq_ge)
open scoped Interval
set_option maxHeartbeats 760000

variable {k s t r a b : ℝ}

theorem error_integrable (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t => (raw k s t).mean - counter k t) volume a b :=
  (mean_integrable hk s ha hb).sub (counter_integrable hk ha hb)

theorem integrated_mean_error (hk : 0 < k) (s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (integrated k s a b).mean - integratedCounter k a b =
      ∫ t in a..b, (raw k s t).mean - counter k t := by
  rw [integrated_mean hk s ha hb,integratedCounter,intervalIntegral.integral_sub
    (mean_integrable hk s ha hb) (counter_integrable hk ha hb)]

theorem integrated_mean_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ha : r ≤ a) (hb : r ≤ b) :
    |(integrated k s a b).mean - integratedCounter k a b| ≤
      meanBound r * |b-a| / k^2 := by
  rw [integrated_mean_error (zero_lt_one.trans_le hk) s (hr.trans_le ha) (hr.trans_le hb),
    ← Real.norm_eq_abs, mul_div_right_comm]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  rw [Real.norm_eq_abs]
  exact mean_uniform hk hr hs ((le_min ha hb).trans (uIoc_subset_uIcc hu).1)

theorem integrated_mean_summable (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n => |(integrated (freq n) s a b).mean - integratedCounter (freq n) a b|) := by
  let r := min s (min a b)
  have hr : 0 < r := lt_min hs (lt_min ha hb)
  have hrs : r ≤ s := min_le_left _ _
  obtain ⟨hra,hrb⟩ := le_min_iff.mp (show r ≤ min a b from min_le_right _ _)
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => integrated_mean_uniform (freq_ge n) hr hrs hra hrb) (summable_inv_sq _)

theorem integrated_subtraction_iff (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    Summable (fun n => (integrated (freq n) s a b).mean -
      ((b-a)*freq n/2 + d/freq n)) ↔ d = (1/a-1/b)/16 := by
  apply unique_subtraction
  refine (integrated_mean_summable hs ha hb).congr fun n => ?_
  rw [integratedCounter_eq (freq_pos n) ha hb]

#print axioms error_integrable
#print axioms integrated_mean_error
#print axioms integrated_mean_uniform
#print axioms integrated_mean_summable
#print axioms integrated_subtraction_iff
end ADM.Gowdy.Renorm
