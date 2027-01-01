import GowdyVolumeStoriesGauge
import GowdyVolumePairRef

/-! # A quantitative separation of two calibrated volume histories -/
noncomputable section
namespace ADM.Gowdy.VolumeStories
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumeChannel VolumeEntangled
open ArealFourier (tensor tensor_norm fourier)
open VolumeRotor (separation le_separation separation_le lattice)
open VolumeSequence (Matches)
open VolumeStrong (Budget Concentrates)
open VolumeFloor (primitive)
open VolumePhase (μ)
open VolumeGraph (Refines)
open scoped InnerProductSpace ENNReal
open VolumeConcentration (Calibration calibrate travel)
variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
  (h : VolumePairRef.Limit N m δ η hbar H D R φ g l u)
local notation "d₁" => (primitive l - primitive g)
local notation "d₂" => (primitive u - primitive g)

include h

theorem calibrated : Calibration (travel d₁) ∧ Calibration (travel d₂) := by
  have hl : Differentiable ℝ d₁ := h.low.differentiable.sub h.floor.speed.differentiable
  have hu : Differentiable ℝ d₂ := h.high.differentiable.sub h.floor.speed.differentiable
  constructor
  · refine calibrate hl.continuous (monotone_of_deriv_nonneg hl ?_)
    intro t
    rw [((h.low.derivative t).sub (h.floor.derivative t)).deriv]
    exact sub_nonneg.mpr (h.ground_le_low t)
  · refine calibrate hu.continuous (monotone_of_deriv_nonneg hu ?_)
    intro t
    rw [((h.high.derivative t).sub (h.floor.derivative t)).deriv]
    exact sub_nonneg.mpr (h.ground_le_high t)

theorem increase {s t : ℝ} (hs : -H ≤ s) (hst : s ≤ t) (ht : t ≤ H) :
    D * (t-s) ≤ (primitive u t - primitive l t) - (primitive u s - primitive l s) := by
  have hd : Differentiable ℝ (primitive u - primitive l) :=
    h.high.differentiable.sub h.low.differentiable
  refine (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
    hd.differentiableOn ?_ s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  intro x hx
  have hm : x ∈ Icc s t := interior_subset hx
  rw [((h.high.derivative x).sub (h.low.derivative x)).deriv]
  exact le_sub_iff_add_le'.mpr (h.gap _ ⟨hs.trans hm.1,hm.2.trans ht⟩)

theorem displacement {t : ℝ} (ht : |t| ≤ H) :
    D * |t| ≤ |primitive l t - primitive u t| := by
  have hz (f : ℝ → ℝ) : primitive f 0 = 0 := by simp [primitive]
  have hH := (abs_nonneg _).trans ht
  rcases le_total 0 t with hp|hn
  · have e := increase h (neg_nonpos.mpr hH) hp (abs_le.mp ht).2
    rw [hz,hz,sub_zero,sub_zero,sub_zero] at e
    rw [abs_of_nonneg hp,abs_sub_comm]
    exact e.trans (le_abs_self _)
  · have e := increase h (abs_le.mp ht).1 hn hH
    rw [hz,hz,sub_zero,zero_sub,zero_sub,neg_sub] at e
    rw [abs_of_nonpos hn]
    exact e.trans (le_abs_self _)

theorem corrected_gap {t : ℝ} (ht : |t| ≤ H) :
    D * |t| ≤ |d₁ t - d₂ t| := by
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact displacement h ht

#print axioms calibrated
#print axioms increase
#print axioms displacement
#print axioms corrected_gap

end ADM.Gowdy.VolumeStories
