import TorusShellEntire

/-! # The sharp single-mode Husimi disk inequality at any center -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Polynomial

private theorem plane_integral (g : ℂ → ℝ) :
    (∫ z, g z ∂plane) = ∫ z, density z * g z := by
  have hm : Measurable (fun z : ℂ => ENNReal.ofReal (density z)) := by
    apply Measurable.ennreal_ofReal
    unfold density
    fun_prop
  rw [plane,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le,smul_eq_mul]

private theorem density_translate (P : Polynomial ℂ) (c z : ℂ) :
    density (z+c) * ‖P.eval (z+c)‖^2 =
      Real.exp (-‖c‖^2) * (density z * ‖displaced P c z‖^2) := by
  have h : -‖z+c‖^2 = -‖c‖^2 + -‖z‖^2 + ((-conj c*z).re + (-conj c*z).re) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [density,density,displaced,norm_mul,mul_pow,Complex.norm_exp,h,
    Real.exp_add,Real.exp_add,Real.exp_add]
  ring

theorem mass_shift (P : Polynomial ℂ) (c : ℂ) (r : ℝ) :
    (∫ z in Metric.closedBall c r, ‖P.eval z‖^2 ∂plane) =
      Real.exp (-‖c‖^2) * mass (displaced P c) r := by
  rw [mass,← integral_indicator measurableSet_closedBall,← integral_indicator (disk_meas r),
    plane_integral,plane_integral,← integral_const_mul]
  rw [← integral_add_right_eq_self _ c]
  apply integral_congr_ae
  filter_upwards with z
  have he : z + c ∈ Metric.closedBall c r ↔ z ∈ disk r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_right,mem_disk]
  by_cases hz : z ∈ disk r
  · rw [indicator_of_mem (he.mpr hz),indicator_of_mem hz]
    exact density_translate _ _ _
  rw [indicator_of_notMem (mt he.mp hz),indicator_of_notMem hz,mul_zero,mul_zero,mul_zero]

theorem disk_limit : Tendsto (fun R : ℝ => plane.real (disk R)) atTop (𝓝 1) := by
  have ht : Tendsto (fun R : ℝ => Real.exp (-R^2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)))
  have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ht
  rw [sub_zero] at hh
  exact hh.congr' (by filter_upwards [eventually_ge_atTop 0] with R hR using (disk_mass hR).symm)

/-- Any polynomial times the Gaussian reference density. The bound is uniform in the center. -/
theorem planar (P : Polynomial ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hi : Integrable (fun z => ‖P.eval z‖^2) plane) :
    (∫ z in Metric.closedBall c r, ‖P.eval z‖^2 ∂plane) ≤
      (1 - Real.exp (-r^2)) * ∫ z, ‖P.eval z‖^2 ∂plane := by
  let M (R : ℝ) := ∫ z in Metric.closedBall c R, ‖P.eval z‖^2 ∂plane
  have H := disk_limit.const_mul (M r)
  rw [mul_one] at H
  refine le_of_tendsto H ?_
  filter_upwards [eventually_ge_atTop r] with R hrR
  change M r * plane.real (disk R) ≤ _
  have h : M r * plane.real (disk R) ≤ M R * plane.real (disk r) := by
    unfold M
    rw [mass_shift,mass_shift,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (displaced_order P c hr hrR) (Real.exp_pos _).le
  rw [← disk_mass hr,mul_comm (plane.real _)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)) measureReal_nonneg)

#print axioms planar

end ADM.Quantum.AntiWick.Infinite.Shell
