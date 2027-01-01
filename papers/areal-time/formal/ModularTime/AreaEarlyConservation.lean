import ModularTime.AreaEarlySlopeDeriv

/-! Normalization from the real integral equations and the high-frequency
limit. No hypothesis of a unit determinant is needed. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1100000

def invariant (u : ℝ) :=
  (power u)^2+(power u/exp u)*rawSlope (exp u)-(response u)^2

theorem invariant_deriv (u : ℝ) : HasDerivAt invariant 0 u := by
  convert (((power_deriv u).pow 2).add
    ((raw_power_deriv u).mul (slope_deriv u))).sub ((response_deriv u).pow 2) using 1
  field_simp
  ring

theorem scaled_cross_high :
    Tendsto (fun u => exp u*response u) atTop (𝓝 (1/2)) :=
  cross_high_limit.comp tendsto_exp_atTop

theorem scaled_slope_high :
    Tendsto (fun u => exp u*rawSlope (exp u)) atTop (𝓝 (1/2)) :=
  slope_high_limit.comp tendsto_exp_atTop

theorem raw_slope_high :
    Tendsto (fun u => rawSlope (exp u)) atTop (𝓝 0) := by
  have h := scaled_slope_high.div_atTop tendsto_exp_atTop
  simpa only [Pi.div_apply,mul_div_cancel_left₀ _ (exp_pos _).ne'] using h

theorem raw_cross_high :
    Tendsto response atTop (𝓝 0) := cross_zero_limit.comp tendsto_exp_atTop

theorem invariant_one (u : ℝ) : invariant u = 1 := by
  have hi : Tendsto invariant atTop (𝓝 1) := by
    have h := ((power_high_limit.pow 2).add
      ((power_high_limit.div_atTop tendsto_exp_atTop).mul raw_slope_high)).sub
        (raw_cross_high.pow 2)
    simpa only [one_pow,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] using h
  have hc : invariant = (fun _ => invariant u) :=
    funext (fun v => is_const_of_deriv_eq_zero (fun x => (invariant_deriv x).differentiableAt)
      (fun x => (invariant_deriv x).deriv) v u)
  rw [hc] at hi
  exact tendsto_nhds_unique tendsto_const_nhds hi

theorem power_pos (u : ℝ) : 0 < power u := by
  have hn : 0 ≤ power u := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg (fun v => mul_nonneg
      ((weight_pos _).le.trans (atten_bounds _).1) (bessel_nonneg v))
  rcases hn.eq_or_lt with h|h
  · have he := invariant_one u
    rw [invariant,← h,zero_div,zero_mul,zero_pow (by decide : 2 ≠ 0)] at he
    linarith only [he,sq_nonneg (response u)]
  exact h

theorem power_second_high :
    Tendsto (fun u => (exp u)^2*(power u-1)) atTop (𝓝 (-(1/8))) := by
  have ht := (((scaled_cross_high.pow 2).sub (power_high_limit.mul scaled_slope_high)).div
    (power_high_limit.add_const 1) (by norm_num))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards with u
  have h := invariant_one u
  unfold invariant at h
  have hp := power_pos u
  simp only [Pi.div_apply]
  field_simp at h ⊢
  linear_combination -h

end ModularTime.Gowdy.Early
