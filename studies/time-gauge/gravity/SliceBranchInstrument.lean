import SliceBranchScore

/-! # One finite clock for two distinct initial momenta -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
/-- Resolution may grow arbitrarily slowly as the Planck scale decreases. -/
def Reads (D : ℝ) : Prop :=
  ∀ (w : Window u a), WaveBounds u a → ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ψ χ : ℝ → ↥neutral), Localized (label β ρ γ₁ 0) ψ →
      Localized (label β ρ γ₂ 0) χ →
      ∀ n : ℝ → ℕ, Tendsto n (𝓝[>] 0) atTop →
        Joint q₁ q₂ D ρ n (packetState β ρ w ψ) (packetState β ρ w χ)

variable {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
    {ψ χ : ℝ → ↥neutral} {n : ℝ → ℕ}

/-- Normalize once at preparation and evolve with a single propagator. -/
def prepare (ψ χ : ℝ → ↥neutral) (z v : ℂ) (h : ℝ) :=
  normalized (z • ψ h + v • χ h)

theorem propagate (z v : ℂ) (h t : ℝ) :
    packetState β ρ w (prepare ψ χ z v) h t =
      normalized (z • packetState β ρ w ψ h t + v • packetState β ρ w χ h t) := by
  have he (U : ↥neutral ≃ₗᵢ[ℂ] ↥neutral) (x : ↥neutral) : U (normalized x) = normalized (U x) := by
    rw [normalized,normalized,map_smul,LinearIsometryEquiv.norm_map]
  unfold packetState prepare
  rw [he,map_add,map_smul,map_smul]

theorem synchronous (hr : Joint q₁ q₂ D ρ n (packetState β ρ w ψ) (packetState β ρ w χ))
    (hD : 0 ≤ D) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] 0, ∀ z v : ℂ, ‖z‖^2 + ‖v‖^2 = 1 →
      ‖prepare ψ χ z v h‖ = 1 ∧ ∀ t : ℝ, |t| ≤ D →
        Resolved (meter a ρ j p₁ p₂ h) (n h)
          (packetState β ρ w ψ h t) (packetState β ρ w χ h t)
          (packetState β ρ w (prepare ψ χ z v) h t) z v
          (accurate q₁ q₂ true t η (n h)) (accurate q₁ q₂ false t η (n h)) δ := by
  filter_upwards [hr η hη δ hδ] with h hh z v hz
  have good (t : ℝ) (ht : |t| ≤ D) := hh t t ht ht z v hz
  have hu := (good 0 (by rwa [abs_zero])).unit
  rw [← propagate,packetState,LinearIsometryEquiv.norm_map] at hu
  refine ⟨hu,?_⟩
  intro t ht
  rw [propagate]
  exact good t ht
#print axioms propagate
#print axioms synchronous

end Branch

end ADM.Slice
