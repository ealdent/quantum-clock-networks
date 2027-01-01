import ModularTime.AreaEarlyPenalty
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! First logarithmic moment of unit exponential measure. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1500000

theorem euler_pos : 0 < eulerMascheroniConstant :=
  (by norm_num : (0:ℝ) < 1/2).trans one_half_lt_eulerMascheroniConstant

theorem log_exp_moment :
    (∫ t in Ioi (0:ℝ), log t*exp (-t)) = -eulerMascheroniConstant := by
  have h := Complex.hasDerivAt_GammaIntegral (s:=((1:ℝ):ℂ))
    (by rw [Complex.ofReal_re];exact one_pos)
  have hr := h.real_of_complex
  have hf : Gamma =ᶠ[𝓝 (1:ℝ)] (fun x : ℝ => (Complex.GammaIntegral x).re) := by
    filter_upwards [lt_mem_nhds zero_lt_one] with x hx
    rw [Gamma,Complex.Gamma_eq_integral (by rw [Complex.ofReal_re];exact hx)]
  have hh := (hr.congr_of_eventuallyEq hf).unique hasDerivAt_Gamma_one
  simpa only [Complex.ofReal_one,sub_self,Complex.cpow_zero,one_mul,
     ← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] using hh

theorem log_exp_int : IntegrableOn (fun t => log t*exp (-t)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [log_exp_moment];exact neg_ne_zero.mpr euler_pos.ne')

theorem log_rescale {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z => log z*exp (-(c*z))) (Ioi 0) ∧
    (∫ z in Ioi (0:ℝ), log z*exp (-(c*z))) = (-eulerMascheroniConstant-log c)/c := by
  let g := fun t => log t*exp (-t)-log c*exp (-t)
  have hi : IntegrableOn g (Ioi 0) :=
    log_exp_int.sub ((integrableOn_exp_neg_Ioi 0).const_mul (log c))
  have he : (fun z => g (c*z)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun z => log z*exp (-(c*z))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    dsimp [g]
    rw [log_mul hc.ne' (ne_of_gt hz)]
    ring
  have h := (integrableOn_Ioi_comp_mul_left_iff g 0 hc).mpr (by rw [mul_zero];exact hi)
  refine ⟨h.congr he,?_⟩
  rw [← integral_congr_ae he,integral_comp_mul_left_Ioi g 0 hc,mul_zero,smul_eq_mul]
  unfold g
  rw [integral_sub log_exp_int ((integrableOn_exp_neg_Ioi 0).const_mul (log c)),
    log_exp_moment,integral_const_mul,integral_exp_neg_Ioi,neg_zero,exp_zero,mul_one,
    div_eq_inv_mul]

end ModularTime.Gowdy.Early
