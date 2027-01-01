import ModularTime.AreaEarlyTail
import ModularTime.AreaEarlyLimit

/-! Large product limits by scaling the positive integrals. No
asymptotic expansion of special functions is used here. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter MeasureTheory Topology Cov
set_option maxHeartbeats 1500000

theorem weighted_limit {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hm : (∫ z in Ioi (0:ℝ), f z) = π/2) :
    Tendsto (fun x : ℝ => x*((2/π)*∫ y in Ioi (0:ℝ), f (2*x*y)*weight y))
       atTop (𝓝 (1/2)) := by
  have ht := (scaled_mass hi hm weight_cont (fun v => ⟨(weight_pos v).le, weight_le v⟩)
    (by simp [weight,width])).div_const π
  rw [show π/2/π = 1/2 by field_simp] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have h := integral_comp_mul_left_Ioi (fun v => weight (v/(2*x))*f v)
    0 (show 0 < 2*x by positivity)
  have he (y : ℝ) : 2*x*y/(2*x) = y := by field_simp
  simp only [he,mul_zero,smul_eq_mul,mul_comm (weight _)] at h
  simp only [h,mul_comm (weight _)]
  field_simp

theorem slope_high_limit :
    Tendsto (fun x => x*rawSlope x) atTop (𝓝 (1/2)) :=
  weighted_limit kernel_mass.1 kernel_mass.2

theorem cross_high_limit :
    Tendsto (fun x => x*cross x) atTop (𝓝 (1/2)) :=
  weighted_limit bessel_mass.1 bessel_mass.2

theorem power_high_limit : Tendsto power atTop (𝓝 1) := by
  have ht := (scaled_mass bessel_int bessel_mass.2 atten_cont
    (fun v => ⟨(weight_pos v).le.trans (atten_bounds v).1, (atten_bounds v).2⟩)
    (by simp [atten,width])).comp tendsto_exp_atTop
  have he := ht.const_mul (2/π)
  rw [show 2/π*(π/2)=1 by field_simp] at he
  exact he

theorem cross_zero_limit : Tendsto cross atTop (𝓝 0) := by
  have ht := cross_high_limit.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp

theorem response_pos (u : ℝ) : 0 < response u := by
  have ht : Tendsto response atTop (𝓝 0) := cross_zero_limit.comp tendsto_exp_atTop
  exact (le_of_tendsto ht (show ∀ᶠ x in atTop, response x ≤ response (u+1) from
    (eventually_ge_atTop (u+1)).mono fun _ hx => response_anti.antitone hx)).trans_lt
      (response_anti (by linarith : u < u+1))

end ModularTime.Gowdy.Early
