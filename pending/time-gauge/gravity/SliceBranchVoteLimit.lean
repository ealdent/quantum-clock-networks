import SliceBranchVoteLimitArms

/-! # The finite sign vote agrees with the spectral cut on both prepared arms -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D r t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

variable (hr : Reads q₁ q₂ D) (hs : Split q₁ q₂ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ) (n : ℝ → ℕ) (hn : Tendsto n (𝓝[>] 0) atTop)
include hr hs hb hψ hχ hn

/-- One threshold in h suffices for the full pair of reading windows and
all relative phases and amplitudes, with no lower bound on the latter. -/
theorem limit :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r t : ℝ, |r| ≤ D → |t| ≤ D →
    let x := packetState β ρ w ψ h r
    let y := packetState β ρ w χ h t
    let F := effect (meter a ρ j p₁ p₂ h) (n h)
    let P := Sharp.projection a ρ j p₁ p₂ h
    ‖F x - x‖ < δ ∧ ‖F y‖ < δ ∧ ∀ α ζ : ℂ,
      let z := normalized (α • x + ζ • y)
      ‖F z - P z‖ < δ ∧ ‖F z - (F^2) z‖ < δ := by
  intro δ hδ
  let ε := min (1/4) (δ/24)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have hd : 12*ε < δ := by
    have h : ε ≤ δ / 24 := min_le_right _ _
    linarith only [h,hδ]
  have hd' : ε < δ := by linarith only [he,hd]
  obtain ⟨hp,hq⟩ := hs w hb β ρ ψ χ hψ hχ
  have hj := hr w hb β ρ ψ χ hψ hχ n hn
  filter_upwards [self_mem_nhdsWithin,hj 1 one_pos (ε^2) (sq_pos_of_pos he),
    hp ε he,hq ε he] with h hh hJ hP hQ r t hr' ht'
  have hx : ‖packetState β ρ w ψ h r‖ = 1 := by
    rw [packetState,LinearIsometryEquiv.norm_map,hψ.unit _ hh]
  have hy : ‖packetState β ρ w χ h t‖ = 1 := by
    rw [packetState,LinearIsometryEquiv.norm_map,hχ.unit _ hh]
  obtain ⟨hl,hy',hc⟩ := arms (hermitian a ρ j p₁ p₂ h) (contraction a ρ j p₁ p₂ h)
    hx hy he (hJ r t hr' ht')
  refine ⟨hl.trans hd',hy'.trans hd',?_⟩
  intro α ζ
  have hp' := (le_abs_self _).trans (hP r hr').le
  have hq' := (le_abs_self _).trans (hQ t ht').le
  have h₀ := coherent_bound hc hx hy (show ε ≤ 1/4 from min_le_left _ _)
    hl.le hy'.le hp' hq' α ζ
  exact ⟨h₀.1.trans_lt hd,h₀.2.trans_lt hd⟩

/-- In particular, normalize once, launch, then use one common evolution. -/
theorem synchronous :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α ζ : ℂ, ∀ t : ℝ, |t| ≤ D →
    let z := packetState β ρ w (prepare ψ χ α ζ) h t
    let F := effect (meter a ρ j p₁ p₂ h) (n h)
    let P := Sharp.projection a ρ j p₁ p₂ h
    ‖F z - P z‖ < δ ∧ ‖F z - (F^2) z‖ < δ := by
  intro δ hδ
  filter_upwards [limit hr hs w hb β ρ ψ χ hψ hχ n hn δ hδ] with h hh α ζ t ht
  rw [propagate]
  exact (hh t t ht ht).2.2 α ζ

#print axioms limit
#print axioms synchronous
end ADM.Slice.Branch.Vote
