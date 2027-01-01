import GowdyVolumeSpectralBase
import Mathlib.MeasureTheory.Measure.Real

/-! # The crossing law for each Hilbert vector

Strong continuity removes all point masses. Its distribution function
on closed lower half-lines determines the measure even when the input
is the zero vector. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Family

variable (F : Family E)

theorem cdf_continuous (x : E) : Continuous (F.cdf x) := (F.continuous x).norm.pow 2

theorem cdf_left (x : E) (t : ℝ) : Function.leftLim (F.cdf x) t = F.cdf x t :=
  (F.cdf x).mono.continuousWithinAt_Iio_iff_leftLim_eq.mp (F.cdf_continuous x).continuousWithinAt

instance finite (x : E) : IsFiniteMeasure (F.μ x) :=
  (F.cdf x).isFiniteMeasure (F.bot x) (F.top x)

theorem μ_univ (x : E) : F.μ x univ = ENNReal.ofReal (‖x‖^2) := by
  rw [μ,(F.cdf x).measure_univ (F.bot x) (F.top x),sub_zero]

theorem probability {x : E} (hx : ‖x‖ = 1) : IsProbabilityMeasure (F.μ x) :=
  ⟨by rw [F.μ_univ,hx,one_pow,ENNReal.ofReal_one]⟩

theorem μ_Iic (x : E) (t : ℝ) : F.μ x (Iic t) = ENNReal.ofReal (‖F.P t x‖^2) := by
  rw [μ,(F.cdf x).measure_Iic (F.bot x),sub_zero,cdf_apply]

theorem μ_Ioi (x : E) (s : ℝ) :
    F.μ x (Ioi s) = ENNReal.ofReal (‖x‖^2 - ‖F.P s x‖^2) :=
  (F.cdf x).measure_Ioi (F.top x) s

theorem μ_Ioc (x : E) (s t : ℝ) :
    F.μ x (Ioc s t) = ENNReal.ofReal (‖F.P t x‖^2 - ‖F.P s x‖^2) :=
  (F.cdf x).measure_Ioc s t

theorem μ_singleton (x : E) (s : ℝ) : F.μ x {s} = 0 := by
  rw [μ,StieltjesFunction.measure_singleton,F.cdf_left,sub_self,ENNReal.ofReal_zero]

instance noAtoms (x : E) : NoAtoms (F.μ x) := ⟨F.μ_singleton x⟩

theorem μ_Iio (x : E) (s : ℝ) :
    F.μ x (Iio s) = ENNReal.ofReal (‖F.P s x‖^2) := by
  rw [μ,(F.cdf x).measure_Iio (F.bot x),F.cdf_left,sub_zero,cdf_apply]

theorem μ_Ici (x : E) (s : ℝ) :
    F.μ x (Ici s) = ENNReal.ofReal (‖x‖^2 - ‖F.P s x‖^2) := by
  rw [μ,(F.cdf x).measure_Ici (F.top x),F.cdf_left,cdf_apply]

theorem μ_Icc (x : E) (s t : ℝ) :
    F.μ x (Icc s t) = ENNReal.ofReal (‖F.P t x‖^2 - ‖F.P s x‖^2) := by
  rw [μ,StieltjesFunction.measure_Icc,F.cdf_left,cdf_apply,cdf_apply]

theorem μ_Ioo (x : E) (s t : ℝ) :
    F.μ x (Ioo s t) = ENNReal.ofReal (‖F.P t x‖^2 - ‖F.P s x‖^2) := by
  rw [μ,StieltjesFunction.measure_Ioo,F.cdf_left,cdf_apply,cdf_apply]

theorem μ_Ico (x : E) (s t : ℝ) :
    F.μ x (Ico s t) = ENNReal.ofReal (‖F.P t x‖^2 - ‖F.P s x‖^2) := by
  rw [μ,StieltjesFunction.measure_Ico,F.cdf_left,F.cdf_left,cdf_apply,cdf_apply]

theorem μ_unique (x : E) {ν : Measure ℝ}
    (h : ∀ t, ν (Iic t) = ENNReal.ofReal (‖F.P t x‖^2)) : ν = F.μ x :=
  (Measure.ext_of_Iic (F.μ x) ν fun t => (F.μ_Iic x t).trans (h t).symm).symm

theorem real_univ (x : E) : (F.μ x).real univ = ‖x‖^2 := by
  rw [measureReal_def,F.μ_univ,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem real_Iic (x : E) (t : ℝ) : (F.μ x).real (Iic t) = ‖F.P t x‖^2 := by
  rw [measureReal_def,F.μ_Iic,ENNReal.toReal_ofReal (sq_nonneg _)]

#print axioms cdf_continuous
#print axioms cdf_left
#print axioms finite
#print axioms μ_univ
#print axioms probability
#print axioms μ_Iic
#print axioms μ_Ioi
#print axioms μ_Ioc
#print axioms μ_singleton
#print axioms noAtoms
#print axioms μ_Iio
#print axioms μ_Ici
#print axioms μ_Icc
#print axioms μ_Ioo
#print axioms μ_Ico
#print axioms μ_unique
#print axioms real_univ
#print axioms real_Iic

end Family
end ADM.Gowdy.VolumeSpectral
