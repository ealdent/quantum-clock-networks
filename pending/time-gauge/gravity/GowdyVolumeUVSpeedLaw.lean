import GowdyVolumeUVSpeedProject
import GowdyVolumeUVLog

/-! # The whole volume law follows a single displacement to first order in absolute step error -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}

open ArealWindow (event)
open History (shift)

def displacement (A h : ℝ) : ℝ := drift A h (cutIndex h)

theorem Realizes.drift_uniform (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ∀ᵐ k : ℝ, ‖⟪Ω,U A (A+h) (tensor f Ω) k⟫_ℂ - phase (k * (-displacement A h)) * f k‖ ≤
        C * |h| * ‖f k‖ := by
  obtain ⟨C,hC,hc⟩ := hU.drift_error hL hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,cutIndex_eventually] with h he ha
  exact he _ ha.1 ha.2.1 ha.2.2

theorem Realizes.event_drift (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ S : Set ℝ, ∀ hS : MeasurableSet S,
      |‖event hS (fourier (U A (A+h) (tensor f Ω)))‖ ^ 2 -
        ‖event hS (shift (-displacement A h) (fourier (tensor f Ω)))‖ ^ 2| ≤ C * |h| := by
  obtain ⟨C,hC,hc⟩ := hU.drift_uniform hL hs
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc] with h he
  intro S hS
  have hn : ‖U A (A+h) (tensor f Ω)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,tensor_norm,hf,vacuum_unit,one_mul]
  rw [mul_assoc]
  exact VolumeUVDetector.compare_event vacuum_unit hf hn (by positivity) he hS

theorem Realizes.cdf_drift (hU : Realizes U L) (hL : FiniteRate L A f)
    (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (hf : ‖f‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ c : ℝ,
      |cdf (U A (A+h) (tensor f Ω)) c -
        cdf (tensor f Ω) (c+displacement A h)| ≤ C * |h| := by
  obtain ⟨C,hC,hc⟩ := hU.drift_uniform hL hs
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hc] with h he
  intro c
  have hn : ‖U A (A+h) (tensor f Ω)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,tensor_norm,hf,vacuum_unit,one_mul]
  rw [mul_assoc,← sub_neg_eq_add c (displacement A h)]
  exact VolumeUVDetector.compare_left vacuum_unit hf hn (by positivity) he c

#print axioms displacement
#print axioms Realizes.drift_uniform
#print axioms Realizes.event_drift
#print axioms Realizes.cdf_drift

end ADM.Gowdy.VolumeUV
