import GowdyVolumeUVPushFieldBase
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! # The vacuum distribution of the two quadrature squares -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_add phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

private theorem integrand (t x : ℝ) :
    (ENNReal.ofReal (Real.exp (-x))).toReal •
      Complex.exp ((t:ℂ) * (x:ℂ) * Complex.I) =
    Complex.exp ((-(1 - Complex.I * (t:ℂ))) * (x:ℂ)) := by
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,← Complex.coe_smul,smul_eq_mul,
    Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

/-- The shear at `2*t` tests the full quadrature square at Fourier argument `t`. -/
theorem push_vacuum_char (t : ℝ) :
    charFun ((volume.restrict (Ioi (0:ℝ))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x)))) t =
    ⟪ket 0,push (2*t) (ket 0)⟫_ℂ := by
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) := by fun_prop
  have hn : (-(1 - Complex.I * (t:ℂ))).re < 0 := by simp
  rw [charFun_apply_real,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),push_overlap]
  simp only [integrand]
  rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    neg_div_neg_eq,one_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    show Complex.I * (2 * (t:ℂ)) / 2 = Complex.I * (t:ℂ) by ring]

/-- This characteristic function determines the unit-rate exponential law uniquely. -/
theorem push_vacuum_law {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t : ℝ, charFun μ t = ⟪ket 0,push (2*t) (ket 0)⟫_ℂ) :
    μ = (volume.restrict (Ioi (0:ℝ))).withDensity (fun x => ENNReal.ofReal (Real.exp (-x))) := by
  haveI : IsProbabilityMeasure ((volume.restrict (Ioi (0:ℝ))).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-x)))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ (fun x => (Real.exp_pos _).le)),
      integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]
  exact Measure.ext_of_charFun (funext fun t => (h t).trans (push_vacuum_char t).symm)

#print axioms push_vacuum_char
#print axioms push_vacuum_law

end ADM.Gowdy.VolumeUV
