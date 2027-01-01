import SliceOrbitNoiseWindow

/-! # Intrinsic variance cost on the same ensemble -/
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

theorem ensemble_variance (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h p : ℝ) (hA : IsSelfAdjoint A) :
    ensemble a ρ j h p (leak J A)^2 =
      ∫ r in (0:ℝ)..1, (⟪rayState a ρ j h p r,
        intrinsic J A (rayState a ρ j h p r)⟫_ℂ).re := by
  simp only [ensemble,rms_sq,intrinsic_state J hA]

variable {W : ℝ} {R : End} (hd : Detects a ρ j h p W R)
include hd

theorem Detects.variance (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    (he : compress J A = meter a ρ j h) (he' : compress J B = R) :
    W * h ≤ a*|p| * (ensemble a ρ j h p (leak J A)^2 +
      ensemble a ρ j h p (leak J B)^2) := by
  rw [← le_div_iff₀ hh, mul_div_right_comm]
  refine (hd.unbiased J ha hh hA hB hc he he').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (ensemble a ρ j h p (leak J A) -
    ensemble a ρ j h p (leak J B))]

theorem Detects.noise (ha : 0 < a) (hh : 0 < h) (hp : p ≠ 0)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B)
    (he : compress J A = meter a ρ j h) (he' : compress J B = R) :
    Real.sqrt (W*h / (2*a*|p|)) ≤
      max (ensemble a ρ j h p (leak J A)) (ensemble a ρ j h p (leak J B)) := by
  have hr : 0 ≤ ensemble a ρ j h p (leak J A) := rms_nonneg _
  have hs : 0 ≤ ensemble a ρ j h p (leak J B) := rms_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨le_max_of_le_left hr,(div_le_iff₀ (by positivity)).mpr ?_⟩
  refine (hd.variance J ha hh hA hB hc he he').trans ?_
  rw [show 2*a*|p| = a*|p| * 2 by ring,← mul_assoc, mul_comm _ (a*|p|),mul_assoc (a*|p|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total (ensemble a ρ j h p (leak J A)) (ensemble a ρ j h p (leak J B)) with hl|hl
  · rw [max_eq_right hl]
    nlinarith
  rw [max_eq_left hl]
  nlinarith
#print axioms ensemble_variance
#print axioms Detects.variance
#print axioms Detects.noise

end Kick

end ADM.Slice
