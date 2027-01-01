import ModularTime.AreaEarlyNicholson

/-! A convergent difference of two individually divergent integrals.
Constant sign in each section also gives the exact absolute mass. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov Shared
set_option maxHeartbeats 1200000

def contrast (v x : ℝ) := (atten (v/(2*x))-atten (1/(2*x)))/x

theorem reciprocal_width {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    width (2*x/v) = (2*x/v)*width (v/(2*x)) := by
  have hp := width_pos (v/(2*x))
  apply (sq_eq_sq₀ (width_pos _).le (by positivity)).mp
  rw [mul_pow,width_sq,width_sq]
  field_simp
  ring

theorem rapidity_scale {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    HasDerivAt (fun z => rapidity (2*z/v)) (atten (v/(2*x))/x) x := by
  convert (rapidity_deriv _).comp x (((hasDerivAt_id' x).const_mul 2).div_const v) using 1
  rw [reciprocal_width hv hx,atten]
  have hp := width_pos (v/(2*x))
  field_simp

theorem width_tail (v : ℝ) :
    Tendsto (fun x => 1+width (v/(2*x))) atTop (𝓝 2) := by
  have h := tendsto_const_nhds.div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)) (a:=v)
  have hc := (width_deriv 0).continuousAt.tendsto.comp h
  simpa [width,Function.comp_def,one_add_one_eq_two] using hc.const_add 1

theorem contrast_limit {v : ℝ} (hv : 0 < v) :
    Tendsto (fun x => rapidity (2*x/v)-rapidity (2*x/1)) atTop (𝓝 (-log v)) := by
  have h := ((width_tail v).div ((width_tail 1).const_mul v) (by positivity)).log
    (by positivity)
  rw [show (2:ℝ)/(v*2) = v⁻¹ by field_simp,log_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold rapidity
  rw [Pi.div_apply,← log_div (pos_plus _).ne' (pos_plus _).ne',
    reciprocal_width hv hx,reciprocal_width one_pos hx]
  congr 1
  have hp := width_pos (1/(2*x))
  field_simp

theorem contrast_sign {v w x : ℝ} (hv : 0 < v) (h : v ≤ w) (hx : 0 < x) :
    atten (w/(2*x)) ≤ atten (v/(2*x)) :=
  one_div_le_one_div_of_le (width_pos _) (width_mono (by positivity)
    (div_le_div_of_nonneg_right h (by positivity)))

theorem contrast_mass {v : ℝ} (hv : 0 < v) :
    IntegrableOn (contrast v) (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), contrast v x) = -log v ∧
    (∫ x in Ioi (0:ℝ), |contrast v x|) = |log v| := by
  let f := fun x => rapidity (2*x/v)-rapidity (2*x/1)
  have hc : ContinuousWithinAt f (Ici 0) 0 := by
    have hr : Continuous rapidity := continuous_iff_continuousAt.mpr
      (fun x => (rapidity_deriv x).continuousAt)
    exact (show Continuous f by unfold f;fun_prop).continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt f (contrast v x) x := by
    rw [contrast,sub_div]
    exact (rapidity_scale hv hx).sub (rapidity_scale one_pos hx)
  have he (hi : IntegrableOn (contrast v) (Ioi 0)) :
      (∫ x in Ioi (0:ℝ), contrast v x) = -log v := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi (contrast_limit hv)]
    simp [f]
  rcases le_total v 1 with h|h
  · have hn (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ contrast v x :=
      div_nonneg (sub_nonneg.mpr (contrast_sign hv h hx)) (le_of_lt hx)
    have hi := integrableOn_Ioi_deriv_of_nonneg hc hd hn (contrast_limit hv)
    refine ⟨hi,he hi,?_⟩
    rw [abs_of_nonpos (log_nonpos hv.le h),← he hi]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => abs_of_nonneg (hn x hx))
  have hn (x : ℝ) (hx : x ∈ Ioi 0) : contrast v x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (contrast_sign one_pos h hx)) (le_of_lt hx)
  have hi := integrableOn_Ioi_deriv_of_nonpos hc hd hn (contrast_limit hv)
  refine ⟨hi,he hi,?_⟩
  rw [abs_of_nonneg (log_nonneg h)]
  convert setIntegral_congr_fun (μ:=volume) (f:=fun x => |contrast v x|)
    (g:=fun x => -contrast v x) measurableSet_Ioi (fun x hx => abs_of_nonpos (hn x hx)) using 1
  rw [integral_neg,he hi,neg_neg]

end ModularTime.Gowdy.Early
