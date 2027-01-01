import GowdyRenormIntegralMean
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The renormalized scalar mean is differentiable as a function of the final area -/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set Filter MeasureTheory
open UV (freq freq_ge freq_pos)
open scoped Topology Interval
set_option maxHeartbeats 850000

variable {s a b t : ℝ}

def meanRate (s t : ℝ) := ∑' n, ((raw (freq n) s t).mean - counter (freq n) t)

def meanChange (s a b : ℝ) :=
  ∑' n, ((integrated (freq n) s a b).mean - integratedCounter (freq n) a b)

/-- A local version of the fundamental theorem, requiring continuity only at positive area. -/
theorem primitive_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ∀ u : ℝ, 0 < u → ContinuousAt f u) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun u => ∫ v in a..u, f v) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (on_positive hf ha ht)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hf t ht) (hf t ht)

theorem meanRate_continuous (hs : 0 < s) (ht : 0 < t) : ContinuousAt (meanRate s) t := by
  let r := min s (t/2)
  have hr : 0 < r := lt_min hs (half_pos ht)
  have hrs : r ≤ s := min_le_left _ _
  have hrt : r < t := (min_le_right _ _).trans_lt (half_lt_self ht)
  have h : ContinuousOn (meanRate s) (Ioi r) := by
    unfold meanRate
    refine continuousOn_tsum (fun n u hu => ?_) (summable_inv_sq (meanBound r)) (fun n u hu => ?_)
    · have hp := hr.trans (show r < u from hu)
      exact ((mean_continuous (freq_pos n) s hp).sub
        (counter_continuous (freq_pos n) hp)).continuousWithinAt
    · rw [Real.norm_eq_abs]
      exact mean_uniform (freq_ge n) hr hrs (le_of_lt hu)
  exact h.continuousAt (lt_mem_nhds hrt)

theorem mean_hasSum (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    HasSum (fun n => (integrated (freq n) s a b).mean - integratedCounter (freq n) a b)
      (∫ t in a..b, meanRate s t) := by
  let r := min s (min a b)
  have hr : 0 < r := lt_min hs (lt_min ha hb)
  have hrs : r ≤ s := min_le_left _ _
  have below (u : ℝ) (hu : u ∈ Ι a b) : r ≤ u :=
    (min_le_right _ _).trans (uIoc_subset_uIcc hu).1
  let f := fun (n : ℕ) (t : ℝ) => (raw (freq n) s t).mean - counter (freq n) t
  have e : HasSum (fun n => ∫ t in a..b, f n t) (∫ t in a..b, meanRate s t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => meanBound r / freq n ^ 2) (fun n => ?_) (fun n => ?_)
      (ae_of_all _ (fun _ _ => summable_inv_sq _)) intervalIntegrable_const ?_
    · exact (intervalIntegrable_iff.mp (error_integrable (freq_pos n) s ha hb)).aestronglyMeasurable
    · refine ae_of_all _ (fun u hu => ?_)
      rw [Real.norm_eq_abs]
      exact mean_uniform (freq_ge n) hr hrs (below u hu)
    · refine ae_of_all _ (fun u hu => Summable.hasSum ?_)
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs,f] using mean_summable hs (hr.trans_le (below u hu))
  exact e.congr_fun fun n => integrated_mean_error (freq_pos n) s ha hb

theorem meanChange_integral (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    meanChange s a b = ∫ t in a..b, meanRate s t :=
  (mean_hasSum hs ha hb).tsum_eq

theorem meanChange_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (meanChange s a) (meanRate s t) t := by
  refine (primitive_deriv (f := meanRate s) (fun _ hu => meanRate_continuous hs hu)
    ha ht).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  exact meanChange_integral hs ha hu

theorem meanChange_add (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    meanChange s a b + meanChange s b t = meanChange s a t := by
  rw [meanChange_integral hs ha hb,meanChange_integral hs hb ht,meanChange_integral hs ha ht]
  have hc (u : ℝ) (hu : 0 < u) := meanRate_continuous hs hu
  exact intervalIntegral.integral_add_adjacent_intervals
    (on_positive hc ha hb) (on_positive hc hb ht)

#print axioms primitive_deriv
#print axioms meanRate_continuous
#print axioms mean_hasSum
#print axioms meanChange_integral
#print axioms meanChange_deriv
#print axioms meanChange_add
end ADM.Gowdy.Renorm
