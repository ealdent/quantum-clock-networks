import SliceOrbitNoiseInitial

/-! # A centered estimate with initial calibration on physical pulses only -/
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

/-- The reference in the second channel can be reset on each input. -/
def spread (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B : Pair.Op F) (b : ℝ → ℝ) : ℝ :=
  rms fun r => ‖B (J (rayState a ρ j h p r)) - (b r:ℂ) • J (rayState a ρ j h p r)‖

theorem center_product (ha : 0 < a) (hh : 0 < h) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hc : Commute A B) (ρ : TorusQuantum.Width) (j : Fin 5)
    (p : ℝ) {b : ℝ → ℝ} (hb : Continuous b) :
    |contrast a ρ j h p (compress J B)| ≤
      a*|p|/h * (2 * ensemble a ρ j h p (mismatch J A (meter a ρ j h)) *
        spread J a ρ j h p B b) := by
  have hv := ray_continuous a ρ j h p
  have hw := J.continuous.comp hv
  exact by_rms ha hh (((mismatch J A (meter a ρ j h)).continuous.comp hv).norm)
    (((B.continuous.comp hw).sub ((Complex.continuous_ofReal.comp hb).smul hw)).norm)
    (fun r => center_state J hA hB hc (hermitian a ρ j h) _ (b r))

theorem first_product (ha : 0 < a) (hh : 0 < h) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hc : Commute A B) (ρ : TorusQuantum.Width) (j : Fin 5)
    (p : ℝ) :
    |contrast a ρ j h p (compress J B)| ≤
      a*|p|/h * (2 * ensemble a ρ j h p (mismatch J A (meter a ρ j h)) * ‖B‖) := by
  have he := center_product J ha hh hA hB hc ρ j p (continuous_const (y:=(0:ℝ)))
  refine he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (rms_nonneg _))) (by positivity))
  simp only [spread,Complex.ofReal_zero,zero_smul,sub_zero]
  exact (ensemble_le a ρ j h p (B ∘L J.toContinuousLinearMap)).trans (norm_comp_iso J B)
#print axioms center_product
#print axioms first_product

end Kick

end ADM.Slice
