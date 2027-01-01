import ModularTime.AreaEarlyKernel

/-! The outer density in the log-area response is normalized. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov Shared
set_option maxHeartbeats 1250000

def weight (y : ℝ) := 1/width y^3

theorem weight_pos (y : ℝ) : 0 < weight y :=
  one_div_pos.mpr (pow_pos (width_pos _) _)

theorem weight_le (y : ℝ) : weight y ≤ 1 := by
  have h : 1 ≤ width y := le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h) |>.trans (by norm_num)

theorem weight_cont : Continuous weight := by
  have h : Continuous width := continuous_iff_continuousAt.mpr
    (fun x => (width_deriv x).continuousAt)
  exact continuous_const.div (h.pow 3) (fun x => (pow_pos (width_pos x) 3).ne')

theorem unit_limit : Tendsto scaleCross atTop (𝓝 1) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (show ∀ x : ℝ, x ≤ 1+x by intro x;linarith) tendsto_id)
  have h1 : Tendsto (fun x : ℝ => 1-(1+x)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    have h2 : width x ≤ 1+x := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have h3 : 0 < 1+x := by positivity
    rw [show 1-(1+x)⁻¹ = x/(1+x) by field_simp;ring,scaleCross]
    exact div_le_div_of_nonneg_left hx (width_pos x) h2
  filter_upwards with x
  rw [scaleCross,div_le_iff₀ (width_pos x),one_mul]
  exact le_sqrt_of_sq_le (by linarith)

theorem weight_int : IntegrableOn weight (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun x _ => cross_deriv x)
    (fun x _ => (weight_pos x).le) unit_limit

theorem weight_mass : (∫ y in Ioi (0:ℝ), weight y) = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f':=weight) (fun x _ => cross_deriv x) weight_int
    unit_limit,scaleCross,zero_div,sub_zero]

end ModularTime.Gowdy.Early
