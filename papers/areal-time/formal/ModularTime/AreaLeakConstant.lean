import ModularTime.AreaLeakAngle

/-! Evaluation of the logarithmic mean of the exterior weight. The formula
includes both the classical prolate case and the excess-speed problem. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open ModularTime.Gowdy.Early

theorem sine_integral : (∫ x in quarter, log (sin x)) = -log 2*π/2 := by
  rw [quarter,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (by positivity : (0:ℝ) ≤ π/2),integral_log_sin_zero_pi_div_two]

theorem sine_int : IntegrableOn (fun x => log (sin x)) quarter := by
  apply Integrable.of_integral_ne_zero
  rw [sine_integral]
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  rw [neg_mul,neg_div]
  exact neg_ne_zero.mpr (by positivity)

theorem cosine_int : IntegrableOn (fun x => log (cos x)) quarter := by
  apply Integrable.of_integral_ne_zero
  rw [quarter,log_cos]
  have h := log_pos (by norm_num : (1:ℝ) < 2)
  rw [neg_mul,neg_div]
  exact neg_ne_zero.mpr (by positivity)

theorem ratio_int : IntegrableOn (fun x => log (ratio x)) quarter := by
  have hc : ContinuousOn (fun x => log (1+cos x)) (Icc (0:ℝ) (π/2)) := by
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have hm := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith only [hx.1,pi_pos],hx.2⟩)
    exact (by positivity : 0 < 1+cos x).ne'
  have hi : IntegrableOn (fun x => log (1+cos x)) quarter :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mp hc.integrableOn_Icc
  apply (sine_int.sub hi).congr
  filter_upwards [ae_restrict_mem (show MeasurableSet quarter from measurableSet_Ioo)] with x hx
  obtain ⟨hs,hc'⟩ := posPair hx
  exact (log_div hs.ne' (by positivity : 1+cos x ≠ 0)).symm

def logMean (b : ℕ) := (2/π)*(∫ x in quarter, log (exterior b (tan x)))

theorem mean (b : ℕ) : logMean b = -log 2-8*b*catalan/π := by
  have he : ∀ᵐ x ∂volume.restrict quarter,
      log (exterior b (tan x)) =
        log (sin x)+2*b*(log (sin x)-log (cos x)+log (ratio x)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => angle_log b h
  unfold logMean
  have hs : Integrable (fun x => log (sin x)) (volume.restrict quarter) := sine_int
  have hc : Integrable (fun x => log (cos x)) (volume.restrict quarter) := cosine_int
  have hr : Integrable (fun x => log (ratio x)) (volume.restrict quarter) := ratio_int
  have hq : (∫ x in quarter, log (cos x)) = -log 2*π/2 := log_cos
  have hi : Integrable (fun x => log (sin x)-log (cos x)) (volume.restrict quarter) := hs.sub hc
  have hj : Integrable (fun x => log (sin x)-log (cos x)+log (ratio x))
      (volume.restrict quarter) := hi.add hr
  rw [integral_congr_ae he,integral_add hs (hj.const_mul _),
    integral_const_mul,integral_add hi hr,integral_sub hs hc,sine_integral,hq,catalan]
  field_simp
  ring

theorem constant (b : ℕ) :
    8*√π*exp (logMean b)=4*√π*exp (-(8*b*catalan/π)) := by
  rw [mean,sub_eq_add_neg,exp_add,exp_neg (log _),exp_log (by norm_num : (0:ℝ)<2)]
  ring

end ModularTime.Gowdy.HistoryReader.Leakage
