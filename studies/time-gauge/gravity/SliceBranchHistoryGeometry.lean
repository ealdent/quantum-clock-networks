import SliceBranchHistory
import SliceBranchHistoryGeometryBase

/-! # Actual finite geometric histories on the two-packet plane -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

open Quantum.TorusAtlas (Gauge)

variable (H : Geometry.Calibrated q₁ q₂ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
include H w hb hψ hχ

/-- Uniform for all products of at most N metric, inverse and extrinsic
curvature readings, any order and any spatial points in the two frames.
The same sector is used at every slot of the limiting word. -/
theorem geometry (N : ℕ) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ L : List Entry,
    L.length ≤ N → (∀ e ∈ L, |e.time| ≤ D) → ∀ b₁ b₂ : Gauge u,
      let ξ := prepare ψ χ z v
      let Q := L.map (ask q₁ q₂ w ρ)
      let p := record (Multi.vacuum q₁ q₂ b₁ false) b₁ γ₁ L
      let q := record (Multi.vacuum q₁ q₂ b₂ true) b₂ γ₂ L
      ‖word β ρ w h Q (ξ h) -
        Tensor.diagonal (Sharp.projection a ρ j p₁ p₂ h) p q (ξ h)‖ < δ ∧
      (‖z‖^2 + ‖v‖^2 = 1 → ‖moment β ρ w ξ Q h - (mix z v p q:ℂ)‖ < δ) := by
  intro δ hδ
  obtain ⟨hS,hc⟩ := sensors q₁ q₂ w ρ
  filter_upwards [words H.split H.pos.le w hb β ρ ψ χ hψ hχ H.inside hS hc N δ hδ,
    moments H.split H.pos.le w hb β ρ ψ χ hψ hχ H.inside hS hc N δ hδ]
    with h hw hm z v L hn hL b₁ b₂
  have ha := admitted q₁ q₂ w ρ hL
  have hn' : (L.map (ask q₁ q₂ w ρ)).length ≤ N := by simpa only [List.length_map] using hn
  obtain ⟨h₁,h₂⟩ := record_pair q₁ q₂ w β ρ H hL b₁ b₂
  dsimp only
  rw [← h₁,← h₂]
  exact ⟨hw z v _ hn' ha,fun hz => hm z v hz _ hn' ha⟩

#print axioms geometry
end ADM.Slice.Branch.History
