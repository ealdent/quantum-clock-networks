import GowdyVolumeConcentrationCalibration

/-! # The unsubtracted and subtracted laws as two recalibrations of a single input -/
noncomputable section
namespace ADM.Gowdy.VolumeConcentration
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeInfluence VolumePhase
open scoped InnerProductSpace ComplexConjugate
variable {s t h : ℝ}

open VolumeSharp VolumeKernel VolumeGraph VolumeTrial
open Weyl (phase)
variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]

variable {φ : ℕ → ℕ} {F : Plane → ℝ} {K : Kernel} {f g d : ℝ → ℝ}
  (w : Coherent N m δ η hbar φ F K f g d)
include w

theorem Coherent.calibrations : Calibration (travel d) ∧ Calibration (travel (d-f)) :=
  ⟨calibrate w.continuous w.strict.monotone,
    calibrate (w.continuous.sub w.compared.floor.continuous) w.excess⟩

theorem Coherent.reading (b c : ℝ) : F (b,c) = seed (c - travel d b) := by
  have hc := w.shift 0 b (c - travel d b)
  rwa [w.compared.observed.law.controls.initial,flight,w.zero,sub_zero,sub_zero,
    show 3/4*b + d b = travel d b from rfl,sub_add_cancel] at hc

theorem Coherent.subtracted (b c : ℝ) :
    VolumeCompared.translated F f (b,c) = seed (c-travel (d-f) b) := by
  change F (b,c+f b) = _
  rw [w.reading]
  congr 1
  simp only [travel,Pi.sub_apply]
  ring

theorem Coherent.rates {a b : ℝ} (hab : a ≤ b) :
    3/4 * (b-a) + g a * (b-a) ≤ travel d b - travel d a ∧
    3/4 * (b-a) ≤ travel (d-f) b - travel (d-f) a := by
  refine ⟨?_,w.calibrations.2.growth hab⟩
  have he : d a - f a ≤ d b - f b := w.excess hab
  have hm := (w.compared.floor.bounds hab).1
  unfold travel
  linarith

theorem Coherent.unchanged_modulus (t p q : ℝ) : ‖K t p q‖ = 1 := by
  rw [w.pure t p q,Weyl.phase_norm]

#print axioms Coherent.calibrations
#print axioms Coherent.reading
#print axioms Coherent.subtracted
#print axioms Coherent.rates
#print axioms Coherent.unchanged_modulus

end ADM.Gowdy.VolumeConcentration
