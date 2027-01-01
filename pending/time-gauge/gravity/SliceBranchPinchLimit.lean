import SliceBranchPinchLimitTag

/-! # Pinched and unpinched clock laws on the common Einstein launch window -/
noncomputable section
namespace ADM.Slice.Branch.Pinch
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D r t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

/-- The probability of disagreeing labels is controlled even without
conditioning on either branch being observed. -/
theorem Agreement.disagreement {P K : End} {N : ℕ} {v : Sample.Hilbert}
    {U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert}
    (ha : Agreement P U K N v δ) :
    ∑ k : Bool × Fin (N+1),
      (if first (Sample.raw N k.2) = k.1 then 0 else Sample.ev v (recorded P U K N k)) < δ := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => ?_) ha.joint
  unfold inferred
  split
  · exact abs_nonneg _
  rw [zero_sub,abs_neg]
  exact le_abs_self _

variable (hr : Reads q₁ q₂ D) (hs : Split q₁ q₂ D) (hD : 0 ≤ D)
variable (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
  (n : ℝ → ℕ) (hn : Tendsto n (𝓝[>] 0) atTop)
include hr hs hD hb hψ hχ hn

/-- All four law comparisons use one threshold for the full interval and
all normalized amplitudes, including arbitrarily small branch weights. -/
theorem joint :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α ζ : ℂ, ‖α‖^2 + ‖ζ‖^2 = 1 →
      ‖prepare ψ χ α ζ h‖ = 1 ∧ ∀ t : ℝ, |t| ≤ D →
      let v := prepare ψ χ α ζ h
      let P := Sharp.projection a ρ j p₁ p₂ h
      let U := clockU (atPlanck β h) ρ w t
      let K := meter a ρ j p₁ p₂ h
      Agreement P U K (n h) v δ ∧ Close P U K (n h) (ψ h) (χ h) v α ζ δ := by
  intro δ hδ
  have he : 0 < δ/4 := by positivity
  have hj := hr w hb β ρ ψ χ hψ hχ n hn
  filter_upwards [self_mem_nhdsWithin,initial hs hD w hb β ρ ψ χ hψ hχ (δ/4) he,
    hj 1 one_pos (δ/4) he] with h hh hi hr' α ζ hw
  obtain ⟨hu,hv⟩ := hi α ζ hw
  refine ⟨hu,?_⟩
  intro t ht
  let U := clockU (atPlanck β h) ρ w t
  have hk := hermitian a ρ j p₁ p₂ h
  have hc := contraction a ρ j p₁ p₂ h
  have hv' := hv U _ hk hc (n h)
  have hq := compare hk hc he (hψ.unit h hh) (hχ.unit h hh) hw hv' (hr' t t ht ht)
  rw [show 4*(δ/4) = δ by ring] at hq
  have hl : δ/4 ≤ δ := by linarith only [hδ]
  exact ⟨hq,⟨hv'.bins.trans_le hl,hv'.joint.trans_le hl⟩⟩

/-- Compare the direct measurement at time t with a commuting measurement
on the initial packet, keeping the full bin law in both protocols. -/
theorem synchronous :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α ζ : ℂ, ‖α‖^2 + ‖ζ‖^2 = 1 →
      ∀ t : ℝ, |t| ≤ D →
      let P := Sharp.projection a ρ j p₁ p₂ h
      let U := clockU (atPlanck β h) ρ w t
      let K := meter a ρ j p₁ p₂ h
      ∑ k, |Sample.prob K (n h) (packetState β ρ w (prepare ψ χ α ζ) h t) k -
        Sample.ev (prepare ψ χ α ζ h) (pinched P U K (n h) k)| < δ := by
  intro δ hδ
  filter_upwards [joint hr hs hD w hb β ρ ψ χ hψ hχ n hn δ hδ] with h hh α ζ hw t ht
  exact ((hh α ζ hw).2 t ht).1.bins

/-- Compare a recorded launch bit plus the late bin against a single late
bin with sign inferred from its raw value. The full joint laws converge,
and the recorded bit and late sign disagree with vanishing probability. -/
theorem synchronous_recorded :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α ζ : ℂ, ‖α‖^2 + ‖ζ‖^2 = 1 →
      ∀ t : ℝ, |t| ≤ D →
      let P := Sharp.projection a ρ j p₁ p₂ h
      let U := clockU (atPlanck β h) ρ w t
      let K := meter a ρ j p₁ p₂ h
      let v := prepare ψ χ α ζ h
      (∑ k, |inferred K (n h) (packetState β ρ w (prepare ψ χ α ζ) h t) k -
        Sample.ev v (recorded P U K (n h) k)| < δ) ∧
      (∑ k : Bool × Fin (n h+1), (if first (Sample.raw (n h) k.2) = k.1 then 0
        else Sample.ev v (recorded P U K (n h) k)) < δ) := by
  intro δ hδ
  filter_upwards [joint hr hs hD w hb β ρ ψ χ hψ hχ n hn δ hδ] with h hh α ζ hw t ht
  have he := ((hh α ζ hw).2 t ht).1
  exact ⟨he.joint,he.disagreement⟩

#print axioms joint
#print axioms synchronous
#print axioms synchronous_recorded
end ADM.Slice.Branch.Pinch
