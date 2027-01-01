import GowdyVolumeFlowGenerator
import GowdyVolumeTraceDerivative

/-! # Boundary values of the probability and radiation currents on a finite band -/
noncomputable section
namespace ADM.Gowdy.VolumeCurrent
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {P C : E →L[ℂ] E}

theorem reflected_rate {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d c) :
    HasDerivAt (fun r => g (c-r)) (-d) 0 := by
  have hg : HasDerivAt g d (c-0) := by simpa only [sub_zero]
  have hm := hg.comp 0 ((hasDerivAt_id' 0).const_sub c)
  simpa only [Function.comp_def,mul_neg,mul_one] using hm

theorem radiation_boundary (hz : TimesK z x) (hb : Band R z)
    (hC : IsSelfAdjoint C) (c : ℝ) :
    2 * (⟪left c (Complex.I • fourier x),Lift C (left c (fourier z))⟫_ℂ).re =
      -(⟪T R c z,C (T R c z)⟫_ℂ).re := by
  have h := weight_rate hC (VolumeShift.derivative hz) c
  rw [shift_zero] at h
  have h' : HasDerivAt (fun t => weight C t (fourier z))
      (⟪T R c z,C (T R c z)⟫_ℂ).re c := derivative_inner hb C c
  refine h.unique ?_
  have he (r : ℝ) : weight C c (shift r (fourier z)) = weight C (c-r) (fourier z) := by
    unfold weight
    rw [left_shift,lift_shift,LinearIsometryEquiv.inner_map_map]
  simp_rw [he]
  exact reflected_rate h'

theorem drift_boundary (hw : TimesK x w) (hb : Band R x) (c : ℝ) :
    2 * (⟪left c (fourier x),left c (Complex.I • fourier w)⟫_ℂ).re =
      -(‖T R c x‖^2) := by
  have h := mass_rate (VolumeShift.derivative hw) c
  rw [shift_zero] at h
  refine h.unique ?_
  simp_rw [left_shift,LinearIsometryEquiv.norm_map]
  exact reflected_rate (VolumeTrace.derivative hb c)

#print axioms reflected_rate
#print axioms radiation_boundary
#print axioms drift_boundary

end ADM.Gowdy.VolumeCurrent
