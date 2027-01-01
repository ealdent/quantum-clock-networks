import SliceBranchTensorTrack

/-! # Continuous bounded anti-Wick detectors on the common time interval -/

noncomputable section
namespace ADM.Slice.Branch.Tensor
open Filter Set
open scoped Topology
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}
  (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
include hs hd hb hψ hχ

/-- Any bounded translation-invariant continuous symbol, without requiring
a finite-mode representation. Use its values on both classical paths. -/
theorem symbol (hm : D ≤ min T₁ T₂) (B : Osgood.Detector) (hc : Continuous B.value) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ t : ℝ, |t| ≤ D →
      ‖(B.dilate (Real.sqrt h)).act (packetState β ρ w (prepare ψ χ z v) h t) -
        clockU (atPlanck β h) ρ w t
          (diagonal (Sharp.projection a ρ j p₁ p₂ h)
            (B.value (label β ρ γ₁ t)) (B.value (label β ρ γ₂ t))
            (prepare ψ χ z v h))‖ < δ := by
  obtain ⟨_,_,g⟩ := q₁.segment.propagation w hb β ρ
  obtain ⟨_,_,k⟩ := q₂.segment.propagation w hb β ρ
  refine compare hs hd w hb β ρ ψ χ hψ hχ (fun h _ => (B.dilate (Real.sqrt h)).act)
    (fun t => B.value (label β ρ γ₁ t)) (fun t => B.value (label β ρ γ₂ t))
    (C:=B.cap + B.cap) ?_ ?_ ?_
  · intro t _
    exact (abs_sub _ _).trans (add_le_add (B.bounded _) (B.bounded _))
  · intro δ hδ
    filter_upwards [(g ψ hψ).2.2.2.1 B hc δ hδ] with h hh t ht
    exact hh t (ht.trans (le_min_iff.mp hm).1)
  · intro δ hδ
    filter_upwards [(k χ hχ).2.2.2.1 B hc δ hδ] with h hh t ht
    exact hh t (ht.trans (le_min_iff.mp hm).2)

/-- A bounded shear meter for any of the five scale-free metric components.
The distinguished launch axis j still labels the initial projection. -/
theorem shear (hm : D ≤ min T₁ T₂) (i : Fin 5) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ t : ℝ, |t| ≤ D →
      ‖Readout.meter a ρ i h (packetState β ρ w (prepare ψ χ z v) h t) -
        clockU (atPlanck β h) ρ w t
          (diagonal (Sharp.projection a ρ j p₁ p₂ h)
            (Readout.pointer u a γ₁ i t) (Readout.pointer u a γ₂ i t)
            (prepare ψ χ z v h))‖ < δ := by
  intro δ hδ
  filter_upwards [symbol hs hd w hb β ρ ψ χ hψ hχ hm (Readout.detector a ρ i)
    (Readout.continuous a ρ i) δ hδ] with h hh z v t ht
  have hs' := hh z v t ht
  rw [Readout.exact_reading q₁.segment w.pos β ρ i (ht.trans (le_min_iff.mp hm).1),
    Readout.exact_reading q₂.segment w.pos β ρ i (ht.trans (le_min_iff.mp hm).2)] at hs'
  exact hs'

#print axioms symbol
#print axioms shear
end ADM.Slice.Branch.Tensor
