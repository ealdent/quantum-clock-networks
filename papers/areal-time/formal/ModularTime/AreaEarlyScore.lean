import ModularTime.AreaEarlyHigh

/-! Derivative of the reciprocal-gain quotient coordinate.
Sensitivity per doublet vanishes at both extremes. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov Shared
set_option maxHeartbeats 1350000

def sensitivity (a : ℝ) := rawSlope (exp a)/width (response a)

theorem axis_deriv (a : ℝ) :
    HasDerivAt (fun u => rapidity (response u)) (-sensitivity a) a := by
  convert (rapidity_deriv _).comp a (response_deriv a) using 1
  unfold sensitivity
  ring

theorem sensitivity_pos (a : ℝ) : 0 < sensitivity a := div_pos (slope_pos _) (width_pos _)

theorem sensitivity_cont : Continuous sensitivity := by
  have hw : Continuous width := continuous_iff_continuousAt.mpr
    (fun x => (width_deriv x).continuousAt)
  have hr : Continuous response := continuous_iff_continuousAt.mpr
    (fun x => (response_deriv x).continuousAt)
  exact (slope_cont.comp continuous_exp).div (hw.comp hr) (fun _ => (width_pos _).ne')

theorem sensitivity_bound (a : ℝ) :
    sensitivity a ≤ 2/π ∧ exp a*sensitivity a ≤ 4/π := by
  have h : sensitivity a ≤ rawSlope (exp a) :=
    div_le_self (slope_pos _).le (width_min _)
  refine ⟨h.trans ?_,?_⟩
  · rw [← slope_zero]
    exact slope_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (exp_pos a).le) (exp_pos a).le
  apply (mul_le_mul_of_nonneg_left (h.trans (slope_high (exp_pos a))) (exp_pos a).le).trans
  exact le_of_eq (by field_simp)

theorem sensitivity_high :
    Tendsto (fun a => exp a*sensitivity a) atTop (𝓝 (1/2)) := by
  have hw := (width_deriv _).continuousAt.tendsto.comp (cross_zero_limit.comp tendsto_exp_atTop)
  have ht := (slope_high_limit.comp tendsto_exp_atTop).div hw (width_pos _).ne'
  rw [show width 0 = 1 by simp [width],div_one] at ht
  convert ht using 1
  ext a
  simp only [Function.comp_def,Pi.div_apply,sensitivity,response,mul_div_assoc]

theorem width_low :
    Tendsto (fun a => width (response a)/(-a)) atBot (𝓝 (2/π)) := by
  have ht := (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop (G:=ℝ))).pow 2
  have h := (ht.add (response_limit.pow 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
  have hp : 0 < -x := neg_pos.mpr hx
  simp only [Function.comp_def,width]
  rw [show (-x)⁻¹^2+(response x / -x)^2 = (1+response x^2)/(-x)^2 by field_simp]
  rw [sqrt_div (by positivity),sqrt_sq hp.le]

theorem sensitivity_low :
    Tendsto (fun a => (-a)*sensitivity a) atBot (𝓝 1) := by
  have ht := slope_limit.div width_low (by positivity)
  rw [div_self (by positivity)] at ht
  convert ht using 1
  ext a
  simp only [sensitivity,Pi.div_apply,div_div_eq_mul_div]
  ring

end ModularTime.Gowdy.Early
