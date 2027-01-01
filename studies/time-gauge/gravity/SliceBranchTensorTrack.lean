import SliceBranchTensorEstimate
import SliceBranchRealize

/-! # Uniform comparison on the two evolving packet sectors -/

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

/-- The projection is applied at launch. The observable and the classical
readings may vary with time. Only the contrast needs to be bounded. -/
theorem compare (A : ℝ → ℝ → AntiWick.Infinite.End) (r l : ℝ → ℝ)
    {C : ℝ} (hc : ∀ t, |t| ≤ D → |r t - l t| ≤ C)
    (ha : UniformZero (𝓝[>] 0) D (fun h t =>
      ‖A h t (packetState β ρ w ψ h t) - (r t:ℂ) • packetState β ρ w ψ h t‖))
    (hb' : UniformZero (𝓝[>] 0) D (fun h t =>
      ‖A h t (packetState β ρ w χ h t) - (l t:ℂ) • packetState β ρ w χ h t‖)) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ t : ℝ, |t| ≤ D →
      ‖A h t (packetState β ρ w (prepare ψ χ z v) h t) -
        clockU (atPlanck β h) ρ w t
          (diagonal (Sharp.projection a ρ j p₁ p₂ h) (r t) (l t)
            (prepare ψ χ z v h))‖ < δ := by
  intro δ hδ
  have h0 : |(0:ℝ)| ≤ D := by rwa [abs_zero]
  have hc0 : 0 ≤ C := (abs_nonneg _).trans (hc 0 h0)
  let ε := min (1/4) (δ / (8*(1+C)))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : 4*((1+C)*ε) < δ := by
    have h : ε ≤ δ / (8*(1+C)) := min_le_right _ _
    linarith only [hδ,(le_div_iff₀ (show 0 < 8*(1+C) by positivity)).mp h]
  obtain ⟨hp,hq⟩ := hs w hb β ρ ψ χ hψ hχ
  filter_upwards [self_mem_nhdsWithin,hp ε he,hq ε he,ha ε he,hb' ε he]
    with h hh hl hr hr₁ hr₂ z v t ht
  have hl' := (le_abs_self _).trans (hl 0 h0).le
  have hr' := (le_abs_self _).trans (hr 0 h0).le
  rw [packetState,clockU,add_zero,TorusUnitary.Path.evolve_self] at hl' hr'
  have ha' := (le_abs_self _).trans (hr₁ t ht).le
  have hb'' := (le_abs_self _).trans (hr₂ t ht).le
  exact (estimate (Sharp.is_projection a ρ j p₁ p₂ h) (clockU (atPlanck β h) ρ w t)
    (hψ.unit h hh) (hχ.unit h hh) (show ε ≤ 1/4 from min_le_left _ _) hl' hr'
    (hc t ht) ha' hb'' z v).trans_lt he'

#print axioms compare
end ADM.Slice.Branch.Tensor
