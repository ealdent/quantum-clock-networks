import SliceBranchPinch
import SliceBranchRealize

/-! # Initial branch preparation controls the complete subsequent pinched laws -/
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

/-- Joint initial bit and late-bin effects, independent of the prepared state. -/
def recorded (P : End) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (K : End) (n : ℕ)
    (k : Bool × Fin (n+1)) : End :=
  branchBlock (if k.1 then P else 1-P) U (Sample.measurement K n k.2)

theorem recorded_detector {P K : End} (hp : IsStarProjection P)
    (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (n : ℕ) :
    ∃ D : Resolve.Detector (Bool × Fin (n+1)) Sample.Hilbert, D.effect = recorded P U K n ∧
      (∀ k, Commute (D.effect k) P) ∧
      (∀ i, ∑ b : Bool, D.effect (b,i) = pinched P U K n i) ∧
      (∀ b : Bool, ∑ i, D.effect (b,i) = if b then P else 1-P) := by
  let D := sampleDetector ha hc n
  exact ⟨jointDetector hp.isSelfAdjoint hp.isIdempotentElem U D,rfl,
    refined_commute U D hp.isIdempotentElem,refined_meter U D P,
    refined_branch U D hp.isIdempotentElem⟩

/-- The ideal tagged mixture is a classical draw of the initial branch
followed by the direct readout on the corresponding unprojected arm. -/
def tagged (K : End) (n : ℕ) (x y : Sample.Hilbert) (α ζ : ℂ)
    (k : Bool × Fin (n+1)) : ℝ :=
  if k.1 then ‖α‖^2 * Sample.prob K n x k.2 else ‖ζ‖^2 * Sample.prob K n y k.2

/-- Two full ℓ¹ bounds, retaining or ignoring the initial label. -/
structure Close (P : End) (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (K : End) (n : ℕ)
    (x y v : Sample.Hilbert) (α ζ : ℂ) (δ : ℝ) : Prop where
  bins : ∑ k, |Sample.ev v (pinched P U K n k) -
      (‖α‖^2 * Sample.prob K n (U x) k + ‖ζ‖^2 * Sample.prob K n (U y) k)| < δ
  joint : ∑ k, |Sample.ev v (recorded P U K n k) - tagged K n (U x) (U y) α ζ k| < δ

variable (hs : Split q₁ q₂ D) (hD : 0 ≤ D)
variable (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ)
include hs hD w hb hψ hχ

/-- Only the time-zero part of Split is required. In particular the same
threshold works for every subsequent unitary, meter and bin count. -/
theorem initial :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α ζ : ℂ, ‖α‖^2 + ‖ζ‖^2 = 1 →
      ‖prepare ψ χ α ζ h‖ = 1 ∧
      ∀ (U : Sample.Hilbert ≃ₗᵢ[ℂ] Sample.Hilbert) (K : End), IsSelfAdjoint K → ‖K‖ ≤ 1 →
      ∀ n : ℕ, Close (Sharp.projection a ρ j p₁ p₂ h) U K n (ψ h) (χ h)
        (prepare ψ χ α ζ h) α ζ δ := by
  intro δ hδ
  let ε := min (1/4) (δ/10)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have hq : ε ≤ 1/4 := min_le_left _ _
  have hd : 8*ε < δ := by
    have hu : ε ≤ δ/10 := min_le_right _ _
    linarith only [hu,hδ]
  obtain ⟨hl,hr⟩ := hs w hb β ρ ψ χ hψ hχ
  filter_upwards [self_mem_nhdsWithin,hl ε he,hr ε he] with h hh h₁ h₂ α ζ hw
  have hz : |(0:ℝ)| ≤ D := by rwa [abs_zero]
  have hp := (le_abs_self _).trans (h₁ 0 hz).le
  have hn := (le_abs_self _).trans (h₂ 0 hz).le
  simp only [packetState,clockU,add_zero,TorusUnitary.Path.evolve_self] at hp hn
  have hx := hψ.unit h hh
  have hy := hχ.unit h hh
  have hP := Sharp.is_projection a ρ j p₁ p₂ h
  constructor
  · have h₀ := initial_norm_error hP.isSelfAdjoint hP.isIdempotentElem hx hy hw hp hn
    have h₃ : 0 < ‖α • ψ h + ζ • χ h‖^2 := by linarith only [(abs_le.mp h₀).1,hq]
    apply normalized_unit
    intro hz'
    rw [hz',norm_zero] at h₃
    norm_num at h₃
  intro U K ha hc n
  exact ⟨(pinched_variation_sharp hP.isSelfAdjoint hP.isIdempotentElem U ha hc hx hy hw hp hn).trans_lt
      (by linarith only [hd,he]),
    (pinched_tagged hP.isSelfAdjoint hP.isIdempotentElem U ha hc hx hy hw hp hn).trans_lt hd⟩

#print axioms recorded_detector
#print axioms initial
end ADM.Slice.Branch.Pinch
