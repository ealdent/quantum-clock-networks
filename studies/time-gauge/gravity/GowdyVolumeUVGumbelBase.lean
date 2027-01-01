import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Reflected, centered Gumbel noise from an exponential variable -/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set
open scoped ENNReal

/-- The unit-rate exponential law on the positive real axis. -/
def expo : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x : ℝ => ENNReal.ofReal (Real.exp (-x)))

instance expo_prob : IsProbabilityMeasure expo where
  measure_univ := by
    rw [expo,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ (fun x => (Real.exp_pos _).le)),
      integral_exp_neg_Ioi_zero,ENNReal.ofReal_one]

/-- The law of `α (log X + γ)` for a unit exponential random variable `X`. -/
def noise (α : ℝ) : Measure ℝ :=
  expo.map (fun x => α * (Real.log x + Real.eulerMascheroniConstant))

instance noise_prob (α : ℝ) : IsProbabilityMeasure (noise α) := by
  unfold noise
  exact Measure.isProbabilityMeasure_map (by fun_prop)

#print axioms expo
#print axioms expo_prob
#print axioms noise
#print axioms noise_prob

end ADM.Gowdy.VolumeUVGamma
