import GowdyVolumeLimitWindow

/-! # Normalized diffuse Borel measures from limiting readings -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

structure Distribution (F : ℝ → ℝ) : Prop where
  mono : Monotone F
  cont : Continuous F
  bot : Tendsto F atBot (𝓝 0)
  top : Tendsto F atTop (𝓝 1)

namespace Distribution
variable {Q : ℝ → ℝ} (hQ : Distribution Q)

def cdf : StieltjesFunction where
  toFun := Q
  mono' := hQ.mono
  right_continuous' _ := hQ.cont.continuousWithinAt

def μ : Measure ℝ := hQ.cdf.measure

theorem prob : IsProbabilityMeasure hQ.μ :=
  ⟨by rw [μ,hQ.cdf.measure_univ hQ.bot hQ.top,sub_zero,ENNReal.ofReal_one]⟩

theorem diffuse : NoAtoms hQ.μ := by
  refine ⟨fun t => ?_⟩
  have hl : Function.leftLim hQ.cdf t = hQ.cdf t :=
    hQ.cdf.mono.continuousWithinAt_Iio_iff_leftLim_eq.mp hQ.cont.continuousWithinAt
  rw [μ,StieltjesFunction.measure_singleton,hl,sub_self,ENNReal.ofReal_zero]

theorem at_most (r : ℝ) : hQ.μ.real (Iic r) = Q r := by
  have h : 0 ≤ Q r :=
    le_of_tendsto hQ.bot ((eventually_le_atBot r).mono fun _ h => hQ.mono h)
  rw [measureReal_def,μ,hQ.cdf.measure_Iic hQ.bot,sub_zero]
  exact ENNReal.toReal_ofReal h

theorem window (hab : a ≤ b) : hQ.μ.real (Ioc a b) = Q b - Q a := by
  rw [measureReal_def,μ,hQ.cdf.measure_Ioc]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (hQ.mono hab))
end Distribution

#print axioms Distribution
#print axioms Distribution.cdf
#print axioms Distribution.μ
#print axioms Distribution.prob
#print axioms Distribution.diffuse
#print axioms Distribution.at_most
#print axioms Distribution.window

end ADM.Gowdy.VolumeLimit
