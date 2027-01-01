import GowdyVolumeUVGumbelBase
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import GowdyWeylAction

/-! # Characteristic function of the reflected, centered Gumbel noise -/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 600000

private theorem char_integrand (α t x : ℝ) (hx : 0 < x) :
    (ENNReal.ofReal (Real.exp (-x))).toReal •
      Complex.exp ((t:ℂ) * ((α * (Real.log x + Real.eulerMascheroniConstant) : ℝ):ℂ) *
        Complex.I) =
    Weyl.phase (-((-α*t)*Real.eulerMascheroniConstant)) *
      ((Real.exp (-x):ℂ) * (x:ℂ)^((1 - Complex.I*((-α*t:ℝ):ℂ)) - 1)) := by
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,← Complex.coe_smul,smul_eq_mul,
    Weyl.phase,Complex.cpow_def_of_ne_zero hn,← Complex.ofReal_log hx.le,
    mul_left_comm (Complex.exp _) (Real.exp (-x):ℂ),← Complex.exp_add]
  push_cast
  ring_nf

/-- Characteristic function with the positive Fourier sign used by the
spectral law. The formula includes the degenerate scale `α = 0`. -/
theorem noise_char (α t : ℝ) :
    charFun (noise α) t =
      Weyl.phase (-((-α*t)*Real.eulerMascheroniConstant)) *
        Complex.Gamma (1 - Complex.I*((-α*t:ℝ):ℂ)) := by
  have hr : 0 < (1 - Complex.I*((-α*t:ℝ):ℂ)).re := by simp
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by fun_prop
  rw [charFun_apply_real,noise,integral_map (by fun_prop) (by fun_prop),expo,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    Complex.Gamma_eq_integral hr,Complex.GammaIntegral,← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun x hx => char_integrand α t x hx)

#print axioms noise_char

end ADM.Gowdy.VolumeUVGamma
