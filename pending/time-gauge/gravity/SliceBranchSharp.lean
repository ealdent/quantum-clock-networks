import SliceBranchSharpBounds
import SliceBranchMeter

/-! # A single exact branch projection on the full neutral packet space -/
noncomputable section
namespace ADM.Slice.Branch.Sharp
open Filter
open scoped Topology
open Quantum Quantum.Motion Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width}

/-- No state, launch trajectory or sampling time enters the projection. -/
def projection (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    AntiWick.Infinite.End :=
  cut (meter a ρ j p₁ p₂ h)

theorem is_projection (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    IsStarProjection (projection a ρ j p₁ p₂ h) :=
  cut_projection _

theorem commutes (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (p₁ p₂ h : ℝ) :
    Commute (projection a ρ j p₁ p₂ h) (meter a ρ j p₁ p₂ h) :=
  cut_commute (hermitian _ _ _ _ _ _)

/-- Transfer the existing residual on its own time interval. -/
theorem accept_on (q : Launch u a j p T ε γ) (w : Window u a) (hD : D ≤ T)
    {x : ℝ → ℝ → ↥neutral}
    (hx : UniformZero (𝓝[>] 0) D (fun h t =>
        ‖meter a ρ j p₁ p₂ h (x h t) -
          ((1/2 + Readout.pointer u a γ j t/2 : ℝ) : ℂ) • x h t‖)) :
    UniformZero (𝓝[>] 0) D (fun h t =>
      ‖projection a ρ j p₁ p₂ h (x h t) - x h t‖) := by
  intro δ hδ
  filter_upwards [hx (3/8*δ) (by positivity)] with h hh t ht
  have hr : 3/8 ≤ 1/2 + Readout.pointer u a γ j t/2 := by
    linarith only [(abs_le.mp (pointer_bound q w (ht.trans hD))).1]
  rw [abs_of_nonneg (norm_nonneg _)]
  refine (accept (hermitian a ρ j p₁ p₂ h) (x h t) hr).trans_lt ?_
  have he := hh t ht
  rw [abs_of_nonneg (norm_nonneg _)] at he
  linarith only [he]

theorem reject_on (q : Launch u a j p T ε γ) (w : Window u a) (hD : D ≤ T)
    {x : ℝ → ℝ → ↥neutral}
    (hx : UniformZero (𝓝[>] 0) D (fun h t =>
        ‖meter a ρ j p₁ p₂ h (x h t) -
          ((-1/2 + Readout.pointer u a γ j t/2 : ℝ) : ℂ) • x h t‖)) :
    UniformZero (𝓝[>] 0) D (fun h t =>
      ‖projection a ρ j p₁ p₂ h (x h t)‖) := by
  intro δ hδ
  filter_upwards [hx (3/8*δ) (by positivity)] with h hh t ht
  have hr : -1/2 + Readout.pointer u a γ j t/2 ≤ -3/8 := by
    linarith only [(abs_le.mp (pointer_bound q w (ht.trans hD))).2]
  rw [abs_of_nonneg (norm_nonneg _)]
  refine (reject (hermitian a ρ j p₁ p₂ h) (x h t) hr).trans_lt ?_
  have he := hh t ht
  rw [abs_of_nonneg (norm_nonneg _)] at he
  linarith only [he]

/-- One common time interval for both launches and all localized families. -/
theorem strong (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧
      (∀ (w : Window u a) (_ : WaveBounds u a) (β : ScaleTT.Frame)
        (ρ : TorusQuantum.Width) (ψ : ℝ → ↥neutral),
        Localized (label β ρ γ₁ 0) ψ → UniformZero (𝓝[>] 0) D (fun h t =>
          ‖projection a ρ j p₁ p₂ h (packetState β ρ w ψ h t) - packetState β ρ w ψ h t‖)) ∧
      (∀ (w : Window u a) (_ : WaveBounds u a) (β : ScaleTT.Frame)
        (ρ : TorusQuantum.Width) (ψ : ℝ → ↥neutral),
        Localized (label β ρ γ₂ 0) ψ → UniformZero (𝓝[>] 0) D (fun h t =>
          ‖projection a ρ j p₁ p₂ h (packetState β ρ w ψ h t)‖)) := by
  obtain ⟨D,hpos,hD,h₁,h₂⟩ := Branch.strong q₁ q₂ hp
  refine ⟨D,hpos,hD,fun w hb β ρ ψ hψ => ?_,fun w hb β ρ ψ hψ => ?_⟩
  · exact accept_on q₁ w (le_min_iff.mp hD).1 (x := packetState β ρ w ψ) (h₁ w hb β ρ ψ hψ)
  · exact reject_on q₂ w (le_min_iff.mp hD).2 (x := packetState β ρ w ψ) (h₂ w hb β ρ ψ hψ)

#print axioms is_projection
#print axioms commutes
#print axioms accept_on
#print axioms reject_on
#print axioms strong
end ADM.Slice.Branch.Sharp
