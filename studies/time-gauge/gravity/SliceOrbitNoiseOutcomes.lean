import SliceOrbitNoiseVariance

/-! # Binary readout errors on explicitly specified preparations -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}
open ContinuousLinearMap Leak
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A B : Pair.Op F} (J : ↥neutral →ₗᵢ[ℂ] F)

def yes (B : End) (v : ↥neutral) : ℝ := (1 + expect B v) / 2

theorem yes_range {B : End} (hb : ‖B‖ ≤ 1) {v : ↥neutral} (hv : ‖v‖ = 1) :
    yes B v ∈ Icc (0:ℝ) 1 := by
  have hb' : |expect B v| ≤ 1 := by
    have h := Osgood.expect_le hv.le (show ‖B-(0:End)‖ ≤ 1 by simpa)
    simpa [expect] using h
  rw [yes]
  constructor <;> linarith [abs_le.mp hb']

theorem bias_loss (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (C R : End) :
    deviation a ρ j h p C R ≤ 4 * max |yes C vacuum - yes R vacuum|
      |yes C (pulse a ρ j h p vacuum) - yes R (pulse a ρ j h p vacuum)| := by
  have hm (v : ↥neutral) : |expect C v - expect R v| = 2*|yes C v - yes R v| := by
    rw [show expect C v - expect R v = 2*(yes C v - yes R v) by unfold yes; ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [deviation,hm,hm]
  generalize |yes C vacuum - yes R vacuum| = x
  generalize |yes C (pulse a ρ j h p vacuum) - yes R (pulse a ρ j h p vacuum)| = y
  linarith [le_max_left x y,le_max_right x y]

variable {W : ℝ} {R : End} (hd : Detects a ρ j h p W R)
include hd

theorem Detects.calibrated (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    (he : ensemble a ρ j h p (mismatch J A (meter a ρ j h)) = 0) :
    W/4 ≤ max |yes (compress J B) vacuum - yes R vacuum|
      |yes (compress J B) (pulse a ρ j h p vacuum) - yes R (pulse a ρ j h p vacuum)| := by
  have h1 := hd.first J ha hh hA hB hc
  rw [he,mul_zero,zero_mul,mul_zero,add_zero] at h1
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm]
  exact h1.trans (bias_loss _ _ _ _ _ _ _)
#print axioms yes_range
#print axioms bias_loss
#print axioms Detects.calibrated

end Kick

end ADM.Slice
