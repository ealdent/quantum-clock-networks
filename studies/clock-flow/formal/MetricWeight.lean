import ClockFlow.GraphMetric
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Scalar calculation for spectral integration. Truncate above,
then take the limit. The fourth moment need not be finite. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open MeasureTheory Set Real Filter Topology

def weight (r t : ℝ) := r^4/(1+(r^2*t)^2)
def arc (n : ℕ) (r : ℝ) := r^2*arctan (r^2*n)

theorem weight_cont : Continuous (Function.uncurry weight) := by
  unfold Function.uncurry weight
  fun_prop (disch := intro t; positivity)

theorem weight_int (n : ℕ) (r : ℝ) : IntegrableOn (weight r) (Ioc 0 n) := by
  have h : Continuous (weight r) := weight_cont.comp (continuous_const.prodMk continuous_id)
  exact h.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem weight_value (n : ℕ) (r : ℝ) : ∫ t in Ioc (0:ℝ) n, weight r t = arc n r := by
  have d (t : ℝ) : HasDerivAt (fun s : ℝ => r^2*arctan (r^2*s)) (weight r t) t := by
    have h := ((hasDerivAt_id' t).const_mul (r^2)).arctan.const_mul (r^2)
    convert h using 1
    unfold weight
    ring
  have g : Continuous (weight r) := weight_cont.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ n),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (g.intervalIntegrable _ _)]
  simp [arc]

theorem arc_bound (n : ℕ) (r : ℝ) : ‖arc n r‖ ≤ π/2 * r^2 := by
  rw [arc,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact abs_le.mpr ⟨by simpa [neg_div] using (neg_pi_div_two_lt_arctan (r^2*n)).le,(arctan_lt_pi_div_two _).le⟩

theorem arc_limit (r : ℝ) : Tendsto (fun n : ℕ => arc n r) atTop (𝓝 (π/2 * r^2)) := by
  by_cases h : r = 0
  · simp [h,arc]
  rw [mul_comm]
  exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_ne_zero h)) |>.const_mul _

end ClockFlow.Ratio
