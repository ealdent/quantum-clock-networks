import GowdyVolumeFlowDerivative
import GowdyVolumeTraceBase

/-! # Unit-width momentum packets on the signed line -/

noncomputable section
namespace ADM.Gowdy.VolumePack
open Filter History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier tensor)
open ArealWindow (event law)
open scoped Topology InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E]
variable {s t l r : ℝ} {v : E} {x : Kin E}

def OnInterval (s : ℝ) (x : Kin E) : Prop :=
  ∀ᵐ k : ℝ, k ∉ Icc s (s+1) → x k = 0

theorem OnInterval.band (hx : OnInterval s x) : Band (|s|+1) x := by
  filter_upwards [hx] with k hk h
  apply hk
  intro hm
  exact h (Icc_subset_Icc (by linarith only [neg_le_abs s]) (by linarith only [le_abs_self s]) hm)

theorem interval_finite (s : ℝ) : volume (Icc s (s+1)) ≠ ⊤ := by
  rw [Real.volume_Icc]
  finiteness

def X (v : E) (s : ℝ) : Kin E :=
  indicatorConstLp 2 measurableSet_Icc (interval_finite s) v

theorem X_ae (v : E) (s : ℝ) : ∀ᵐ k : ℝ, X v s k = if k ∈ Icc s (s+1) then v else 0 := by
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
    (hμs := interval_finite s) (c := v)] with k hk
  rw [X,hk]
  by_cases h : k ∈ Icc s (s+1)
  · rw [indicator_of_mem h,if_pos h]
  rw [indicator_of_notMem h,if_neg h]

theorem X_support (v : E) (s : ℝ) : OnInterval s (X v s) := by
  filter_upwards [X_ae v s] with k hk h
  rw [hk,if_neg h]

theorem X_band (v : E) (s : ℝ) : Band (|s|+1) (X v s) := (X_support v s).band

theorem X_norm (v : E) (s : ℝ) : ‖X v s‖ = ‖v‖ := by
  rw [X,norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,Real.volume_Icc]
  simp

theorem X_unit (hv : ‖v‖ = 1) (s : ℝ) : ‖X v s‖ = 1 := (X_norm v s).trans hv

variable [InnerProductSpace ℂ E]

theorem X_tensor (v : E) (s : ℝ) : X v s = tensor (X (1:ℂ) s) v :=
  (ArealFourier.tensor_indicator measurableSet_Icc (interval_finite s) v).symm

theorem X_shift (v : E) (s : ℝ) : X v s = shift s (X v 0) := by
  apply Lp.ext
  filter_upwards [X_ae v s,shift_ae s (X v 0),
    (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae (X_ae v 0)]
    with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  have he : k ∈ Icc s (s+1) ↔ k-s ∈ Icc 0 (0+1) := by
    rw [mem_Icc,mem_Icc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [he]

theorem OnInterval.shift (hx : OnInterval s x) (a : ℝ) :
    OnInterval (s+a) (History.shift a x) := by
  filter_upwards [shift_ae a x,(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae hx]
    with k hk he hm
  rw [hk]
  apply he
  intro ha
  exact hm ⟨by linarith only [ha.1],by linarith only [ha.2]⟩

#print axioms OnInterval
#print axioms OnInterval.band
#print axioms interval_finite
#print axioms X
#print axioms X_ae
#print axioms X_support
#print axioms X_band
#print axioms X_norm
#print axioms X_unit
#print axioms X_tensor
#print axioms X_shift
#print axioms OnInterval.shift

end ADM.Gowdy.VolumePack
