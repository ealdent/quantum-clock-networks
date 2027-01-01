import GowdyVolumeUVFirst
import GowdyVolumeAccelBox
import GowdyArealEnergyBase
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Exact spectral weight of the scaled first-order profile

The profile is the unnormalized Fourier transform of half the indicator
of the unit interval. Plancherel gives its full mass, and evenness gives
the positive-frequency mass for either sign of the scaling parameter. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open MeasureTheory Filter Set
open scoped Topology
open Weyl (phase)
open VolumeAccel (box box_ae box_integrable box_formula)
open ArealEnergy (integrable_norm_sq integral_norm_sq)
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 240000

/-- Reflection changes the time variable to the forward Fourier convention. -/
theorem profile_transform (s : ℝ) :
    profile s = ∫ u in (0:ℝ)..1, phase (-s*u) * (1/2 : ℂ) := by
  have hr := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u => phase (-s*u) * (1/2 : ℂ)) 1
  rw [sub_self, sub_zero] at hr
  have hp := profile_rescale s 1
  rw [Complex.ofReal_one, one_mul, mul_one] at hp
  rw [hp, ← hr]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show -s*(1-u) = s*(u-1) by ring, mul_one_div]

private def pulse : Weyl.H :=
  box 0 1 (f := fun _ => (1/2 : ℂ)) continuous_const

private theorem pulse_sq : ‖pulse‖^2 = 1/4 := by
  have he : (fun u : ℝ => ‖pulse u‖^2) =ᵐ[volume]
      (Icc (0:ℝ) 1).indicator (fun _ => (1/4 : ℝ)) := by
    filter_upwards [box_ae 0 1 (f := fun _ => (1/2 : ℂ)) continuous_const] with u hu
    unfold pulse
    rw [hu]
    by_cases hm : u ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hm, indicator_of_mem hm, norm_div, norm_one, norm_two_c]
      norm_num
    · simp [hm]
  rw [← integral_norm_sq, integral_congr_ae he, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const, sub_zero, one_smul]

private theorem profile_parseval_ae :
    (fun s : ℝ => ‖profile s‖^2) =ᵐ[volume]
      fun s : ℝ => 2 * Real.pi * ‖Weyl.fourier pulse s‖^2 := by
  have he : ⇑(Weyl.fourier pulse) =ᵐ[volume] Weyl.integralF pulse :=
    VolumeTrace.scalar_formula (box_integrable 0 1 (f := fun _ => (1/2 : ℂ)) continuous_const)
  filter_upwards [he] with s hs
  rw [hs, pulse, box_formula zero_le_one, ← profile_transform, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem profile_sq_integrable : Integrable (fun s : ℝ => ‖profile s‖^2) :=
  ((integrable_norm_sq (Weyl.fourier pulse)).const_mul (2 * Real.pi)).congr
    profile_parseval_ae.symm

theorem profile_sq_integral : (∫ s : ℝ, ‖profile s‖^2) = Real.pi / 2 := by
  rw [integral_congr_ae profile_parseval_ae, integral_const_mul, integral_norm_sq,
    LinearIsometryEquiv.norm_map, pulse_sq]
  ring

theorem profile_sq_even (s : ℝ) : ‖profile (-s)‖^2 = ‖profile s‖^2 := by
  by_cases hs : s = 0
  · simp [hs]
  have h := profile_sq (-s)
  rw [neg_sq, Real.cos_neg, ← profile_sq s] at h
  exact mul_left_cancel₀ (by positivity : (2:ℝ) * s^2 ≠ 0) h

theorem profile_sq_Ioi (c : ℝ) (hc : c ≠ 0) :
    (∫ s in Ioi (0:ℝ), ‖profile (c*s)‖^2) = Real.pi / (4*|c|) := by
  have hi := (integrable_comp_mul_left_iff _ hc).mpr profile_sq_integrable
  have he := integral_comp_neg_Ioi 0 (fun s => ‖profile (c*s)‖^2)
  simp only [mul_neg, profile_sq_even, neg_zero] at he
  have ht := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi
  rw [compl_Ioi, ← he, Measure.integral_comp_mul_left
    (fun s => ‖profile s‖^2), profile_sq_integral, abs_inv, smul_eq_mul] at ht
  calc
    _ = |c|⁻¹ * (Real.pi/2) / 2 := by linarith only [ht]
    _ = _ := by ring

theorem profile_integral (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun L : ℕ => ∫ s in (0:ℝ)..(L:ℝ), ‖profile (c*s)‖^2)
      atTop (𝓝 (Real.pi / (4*|c|))) := by
  rw [← profile_sq_Ioi c hc]
  exact intervalIntegral_tendsto_integral_Ioi 0
    ((integrable_comp_mul_left_iff _ hc).mpr profile_sq_integrable).integrableOn
    tendsto_natCast_atTop_atTop

#print axioms profile_transform
#print axioms profile_sq_integrable
#print axioms profile_sq_integral
#print axioms profile_sq_even
#print axioms profile_sq_Ioi
#print axioms profile_integral

end ADM.Gowdy.VolumeUV
