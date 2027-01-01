import SliceOrbitNoiseOutcomes

/-! # Measurement constraints from the same two preparations -/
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A B : Pair.Op E} (J : ↥neutral →ₗᵢ[ℂ] E)

/-- A list of alternatives that can be applied to the same measurement pair.
The two calibrations are operator equalities after compression. -/
structure Cost (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p W : ℝ)
    (R : End) (A B : Pair.Op E) : Prop where
  test :
    W ≤ deviation a ρ j h p (compress J B) R +
      a*|p|/h * (2 * ensemble a ρ j h p (mismatch J A (meter a ρ j h)) * ‖B‖)
  binary : ensemble a ρ j h p (mismatch J A (meter a ρ j h)) = 0 →
    W/4 ≤ max |yes (compress J B) vacuum - yes R vacuum|
      |yes (compress J B) (pulse a ρ j h p vacuum) - yes R (pulse a ρ j h p vacuum)|
  price : compress J A = meter a ρ j h → compress J B = R →
    W * h ≤ a*|p| * (ensemble a ρ j h p (leak J A)^2 +
      ensemble a ρ j h p (leak J B)^2)
  pair : compress J A = meter a ρ j h → compress J B = R →
    W ≤ a*|p|/h * (2 * ensemble a ρ j h p (leak J A) * ensemble a ρ j h p (leak J B))

theorem Detects.cost {W : ℝ} {R : End} (hd : Detects a ρ j h p W R)
    (ha : 0 < a) (hh : 0 < h)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hc : Commute A B) :
    Cost J a ρ j h p W R A B :=
  ⟨hd.first J ha hh hA hB hc,hd.calibrated J ha hh hA hB hc,
    hd.variance J ha hh hA hB hc,hd.unbiased J ha hh hA hB hc⟩

theorem Cost.both_nonzero {W : ℝ} {R : End} (hc : Cost J a ρ j h p W R A B)
    (hw : 0 < W) (he : compress J A = meter a ρ j h) (he' : compress J B = R) :
    ensemble a ρ j h p (leak J A) ≠ 0 ∧ ensemble a ρ j h p (leak J B) ≠ 0 := by
  have hp := hc.pair he he'
  constructor <;> intro hz <;> simp only [hz,mul_zero,zero_mul] at hp <;> exact hw.not_ge hp
#print axioms Detects.cost
#print axioms Cost.both_nonzero

end Kick

end ADM.Slice
