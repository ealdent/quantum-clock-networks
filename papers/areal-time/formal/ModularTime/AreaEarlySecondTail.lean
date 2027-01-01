import ModularTime.AreaEarlySecondMoments

/-! The leading large-product correction to the normalized cross
and its slope, with an integrable bound independent of the product. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory Cov Shared
set_option maxHeartbeats 1150000

def remainder (y : ℝ) := (width y^2+width y+1)/(4*width y^3*(width y+1))

theorem remainder_cont : Continuous remainder := by
  have hw : Continuous width := continuous_iff_continuousAt.mpr
    (fun x => (width_deriv x).continuousAt)
  unfold remainder
  fun_prop (disch := intro x; have := width_pos x;positivity)

theorem remainder_bound (y : ℝ) : ‖remainder y‖ ≤ 1 := by
  have hp := width_pos y
  have hm : 1 ≤ width y := le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  rw [norm_eq_abs,remainder,abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  nlinarith only [hm,pow_le_pow_right₀ hm (show 1 ≤ 2 by decide),
    pow_le_pow_right₀ hm (show 2 ≤ 3 by decide),pow_le_pow_right₀ hm (show 3 ≤ 4 by decide)]

theorem weight_error (v : ℝ) {x : ℝ} (hx : 0 < x) :
    x^2*(1-weight (v/(2*x))) = remainder (v/(2*x))*v^2 := by
  have h (u : ℝ) : 1-weight u = 4*remainder u*u^2 := by
    have hp := width_pos u
    have he : u^2 = width u^2-1 := by linarith only [width_sq u]
    rw [weight,remainder,he]
    field_simp
    ring
  rw [h]
  field_simp
  ring

theorem tail_average {f : ℝ → ℝ} (hi : IntegrableOn (second f) (Ioi 0)) :
    Tendsto (fun x => ∫ v in Ioi (0:ℝ), remainder (v/(2*x))*second f v) atTop
      (𝓝 (3/8*(∫ v in Ioi (0:ℝ), second f v))) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖second f v‖) _ _ hi.norm
  · filter_upwards with v
    have h := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop v
    have h0 : remainder 0 = 3/8 := by norm_num [remainder,width]
    simpa only [Function.comp_def,id_eq,h0] using
      ((remainder_cont.tendsto _).comp h).mul_const (second f v)
  · filter_upwards with x
    exact (remainder_cont.comp (show Continuous (fun v : ℝ => v/(2*x))
      by fun_prop)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  filter_upwards with x
  filter_upwards with v
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (remainder_bound _)

theorem second_tail {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hm : (∫ z in Ioi (0:ℝ), f z) = π/2) (hj : IntegrableOn (second f) (Ioi 0)) :
    Tendsto (fun x : ℝ => x^2*(1/2-x*((2/π)*∫ y in Ioi (0:ℝ), f (2*x*y)*weight y)))
      atTop (𝓝 ((3/8*(∫ v in Ioi (0:ℝ), second f v))/π)) := by
  apply ((tail_average hj).div_const π).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  let g := fun v => weight (v/(2*x))*f v
  have hg : IntegrableOn g (Ioi (0:ℝ)) :=
    hi.bdd_mul (weight_cont.comp (show Continuous (fun v : ℝ => v/(2*x))
      by fun_prop)).aestronglyMeasurable
      ⟨1,fun y => by rw [norm_eq_abs,abs_of_pos (weight_pos _)];exact weight_le _⟩
  have he (v : ℝ) : remainder (v/(2*x))*second f v = x^2*(f v-g v) := by
    unfold second g
    rw [← mul_assoc,← weight_error v hx]
    ring
  have h := integral_comp_mul_left_Ioi g 0 (show 0 < 2*x by positivity)
  have hy (y : ℝ) : g (2*x*y) = f (2*x*y)*weight y := by
    unfold g
    rw [mul_div_cancel_left₀ _ (by positivity : 2*x ≠ 0),mul_comm]
  simp only [hy,mul_zero,smul_eq_mul] at h
  simp_rw [he]
  rw [integral_const_mul,integral_sub hi hg,hm,h]
  field_simp

end ModularTime.Gowdy.Early
