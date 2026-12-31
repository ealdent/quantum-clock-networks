import SliceBranchSymbolComponents
import SliceBranchTensorSymbol

/-! # A single family of 27 operators tracks both physical geometries -/
noncomputable section
namespace ADM.Slice.Branch.Geometry
open Set Filter Quantum
open Quantum.AntiWick.Infinite (AllMode)
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Motion (Launch label)
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window compact compactSet mem_compactSet compact_subset domain_iff)
open Quantum.Osgood (Detector shearX shearP shearX_canonical shearP_canonical)
open TorusSpace (eval)
open Fiber (clipped clipped_mem clipped_eq clipped_continuous)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}


open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.Osgood (packetState clockU atPlanck)
open Quantum.Motion (WaveBounds)
variable {D : ℝ} {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

/-- One interval with clock readout, a limiting sharp projection at preparation,
and a fixed calibration valid for both trajectories. -/
structure Calibrated (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (D : ℝ) : Prop where
  pos : 0 < D
  inside : D ≤ min T₁ T₂
  reads : Reads q₁ q₂ D
  split : Split q₁ q₂ D
  flags : ∀ t, |t| ≤ D →
    flag p₁ p₂ ((γ₁ t).2.2.1 j) = 1 ∧ flag p₁ p₂ ((γ₂ t).2.2.1 j) = -1

theorem calibrated (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hp : p₁ ≠ p₂) : ∃ D, Calibrated q₁ q₂ D := by
  obtain ⟨A,ha,hm,hr,hs⟩ := Branch.common q₁ q₂ hp
  obtain ⟨B,hb,_,hf⟩ := plateaus q₁ q₂ hp
  refine ⟨min A B,lt_min ha hb,(min_le_left _ _).trans hm,?_,?_,
    fun t ht => hf t (le_min_iff.mp ht).2⟩
  · intro w hw β ρ ψ χ hψ hχ n hn η hη δ hδ
    filter_upwards [hr w hw β ρ ψ χ hψ hχ n hn η hη δ hδ] with h hh r t hr ht
    exact hh r t (le_min_iff.mp hr).1 (le_min_iff.mp ht).1
  · intro w hw β ρ ψ χ hψ hχ
    obtain ⟨h₁,h₂⟩ := hs w hw β ρ ψ χ hψ hχ
    constructor
    · intro δ hδ
      filter_upwards [h₁ δ hδ] with h hh t ht
      exact hh t (le_min_iff.mp ht).1
    · intro δ hδ
      filter_upwards [h₂ δ hδ] with h hh t ht
      exact hh t (le_min_iff.mp ht).1

/-- All nine ordered components of all three tensors. A single small-h
threshold works for arbitrary preparation amplitudes, times in the common
interval, independent gauges, and independent spatial points. -/
theorem Calibrated.track (H : Calibrated q₁ q₂ D)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
    (hχ : Localized (label β ρ γ₂ 0) χ) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l : Kind, ∀ i k : I, ∀ z v : ℂ,
      ∀ t : ℝ, |t| ≤ D → ∀ b₁ b₂ : Gauge u, ∀ x y : X,
      ‖(l.reading u 0 i k).quant w ρ (common q₁ q₂ ρ) h
          (packetState β ρ w (prepare ψ χ z v) h t) -
        clockU (atPlanck β h) ρ w t
          (Tensor.diagonal (Sharp.projection a ρ j p₁ p₂ h)
            (l.sample (Multi.vacuum q₁ q₂ b₁ false) b₁ γ₁ t x i k)
            (l.sample (Multi.vacuum q₁ q₂ b₂ true) b₂ γ₂ t y i k)
            (prepare ψ χ z v h))‖ < δ := by
  intro δ hδ
  refine eventually_all.mpr fun l => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  let F := l.reading u 0 i k
  filter_upwards [Tensor.symbol H.split H.pos.le w hb β ρ ψ χ hψ hχ H.inside
      (F.detector w ρ (common q₁ q₂ ρ)) (F.continuous w ρ (common q₁ q₂ ρ)) δ hδ]
    with h hh z v t ht b₁ b₂ x y
  have e₁ := (calibrated_at q₁ q₂ w b₁ β ρ (ht.trans H.inside) (H.flags t ht)).1
  have e₂ := (calibrated_at q₁ q₂ w b₂ β ρ (ht.trans H.inside) (H.flags t ht)).2
  rw [← l.realize e₁ x i k,← l.realize e₂ y i k]
  exact hh z v t ht

#print axioms calibrated
#print axioms Calibrated.track
end ADM.Slice.Branch.Geometry
