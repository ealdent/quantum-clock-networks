import ClockFlow.GateMetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The derivative of a moving time average uses only its endpoint
values. Estimate two such averages uniformly in the time window. -/
noncomputable section
namespace ClockFlow.Control
open Complex Filter Topology Set MeasureTheory InnerProductSpace
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {K B R S : G →ₗ[ℂ] G} {r s t ε δ : ℝ} {x y : G}

variable [CompleteSpace E] {f k : ℝ → E}

def mean (t : ℝ) (f : ℝ → E) := t⁻¹ • ∫ u in (0:ℝ)..t, f u

theorem edge_rate (p : Continuous f) (t : ℝ) :
    HasDerivAt (fun y => ∫ u in y..y+t, f u) (f t-f 0) 0 := by
  have h (x : ℝ) := intervalIntegral.integral_hasDerivAt_right (p.intervalIntegrable 0 x)
    (p.stronglyMeasurableAtFilter _ _) p.continuousAt
  have a : HasDerivAt (fun y => ∫ u in (0:ℝ)..y+t, f u) (f t) 0 := by
    simpa [Function.comp_def] using (h (0+t)).scomp (0:ℝ) ((hasDerivAt_id' 0).add_const t)
  have m := a.sub (h 0)
  convert m using 1
  ext x
  have e := intervalIntegral.integral_add_adjacent_intervals
    (p.intervalIntegrable (μ := volume) 0 x) (p.intervalIntegrable x (x+t))
  exact (eq_sub_of_add_eq' e)

omit [CompleteSpace E] in
theorem near_mean (h : 0 < t) (p : Continuous f) (q : Continuous k)
    (d : ∀ r ∈ Icc (0:ℝ) t, ‖f r-k r‖ ≤ ε) :
    ‖mean t f-mean t k‖ ≤ ε := by
  have y := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x => f x-k x) (a := 0) (b := t) (C := ε)
    (fun x hx => d x (by rw [uIoc_of_le h.le] at hx; exact Ioc_subset_Icc_self hx))
  rw [mean,mean,← smul_sub,← intervalIntegral.integral_sub
    (p.intervalIntegrable _ _) (q.intervalIntegrable _ _),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h]
  rwa [sub_zero,abs_of_pos h,mul_comm] at y

omit [CompleteSpace E] in
theorem near_edge (h : 0 < t) (d : ∀ r ∈ Icc (0:ℝ) t, ‖f r-k r‖ ≤ ε) :
    ‖t⁻¹ • (f t-f 0)-t⁻¹ • (k t-k 0)‖ ≤ 2*ε/t := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div,
    sub_sub_sub_comm]
  apply div_le_div_of_nonneg_right _ h.le
  exact (norm_sub_le _ _).trans (by linarith [d t (right_mem_Icc.mpr h.le),d 0 (left_mem_Icc.mpr h.le)])

end ClockFlow.Control
