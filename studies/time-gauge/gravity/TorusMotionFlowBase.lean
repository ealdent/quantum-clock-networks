import TorusMotionBase

/-! # Classical input to the moving homogeneous transport theorem -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

/-- Bounds on the scalar wave excess in the closed chart. Mode constants
refer to stored coordinates, before multiplying by the Fourier envelope. -/
structure WaveBounds (u : Atlas s c) (a : ℝ) : Prop where
  nonneg : ∀ d ∈ domain s a, 0 ≤ excess u d
  slots : ∀ i : TensorForm.Index, ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a,
    (d.2.1.2 i)^2 ≤ C * excess u d ∧ (d.2.2.2 i)^2 ≤ C * excess u d
  slope : ∀ D : ℝ, 1 ≤ D → ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ E : ℝ,
    excess u d ≤ E → E ≤ D / exp 1 → ∀ v : TorusAtlas.State, low v = v → ‖v‖ ≤ 1 →
      |fderiv ℝ (excess u) d v| ≤ C * Osgood.phi D E

#print axioms WaveBounds.slope

end ADM.Quantum.Motion
