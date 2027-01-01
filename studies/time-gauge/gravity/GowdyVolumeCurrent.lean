import GowdyVolumeCurrentDensity
import GowdyVolumeCurrentCore

/-! # Absolute continuity of every crossing law, with or without a sign restriction -/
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

open VolumeCrossing
variable (A : Model E)

theorem null_event (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hn : volume S = 0) :
    (crossing A c).event hS = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (t := {v | (crossing A c).event hS v = 0}) ?_
    (isClosed_eq ((crossing A c).event hS).continuous continuous_const) (core_dense x)
  rintro y ⟨z,hz,R,hR,hx,hb⟩
  have hh := has_density A c hR hz hx hb hn
  have ht := (crossing A c).event_norm_sq hS y
  rw [measureReal_def,hh,ENNReal.toReal_zero] at ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

theorem absolutely_continuous (c : ℝ) (x : Kin E) :
    (crossing A c).μ x ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hn
  rw [VolumeSpectral.Family.event_law _ hS,null_event A c hS hn,
    ContinuousLinearMap.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]

theorem sector_null (s : Bool) (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hn : volume S = 0) (x : Kin E) : effect A s c hS x = 0 := by
  unfold effect
  rw [null_event A c hS hn]
  simp

#print axioms null_event
#print axioms absolutely_continuous
#print axioms sector_null

end ADM.Gowdy.VolumeCurrent
