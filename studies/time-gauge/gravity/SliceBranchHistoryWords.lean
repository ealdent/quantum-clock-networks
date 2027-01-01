import SliceBranchHistoryProduct

/-! # Uniform comparison with one binary geometry for all bounded words -/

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

variable (hs : Split q₁ q₂ D) (hd : 0 ≤ D)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
  (hχ : Localized (label β ρ γ₂ 0) χ) (hm : D ≤ min T₁ T₂)
  {S : Set Detector}
include hs hd w hb hψ hχ

theorem initial {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ‖ψ h‖ = 1 ∧ ‖χ h‖ = 1 ∧
      ‖Sharp.projection a ρ j p₁ p₂ h (ψ h) - ψ h‖ ≤ ε ∧
      ‖Sharp.projection a ρ j p₁ p₂ h (χ h)‖ ≤ ε := by
  obtain ⟨hp,hq⟩ := hs w hb β ρ ψ χ hψ hχ
  have h0 : |(0:ℝ)| ≤ D := by rwa [abs_zero]
  filter_upwards [self_mem_nhdsWithin,hp ε he,hq ε he] with h hh hl hr
  have hl' := (le_abs_self _).trans (hl 0 h0).le
  have hr' := (le_abs_self _).trans (hr 0 h0).le
  rw [packetState,clockU,add_zero,TorusUnitary.Path.evolve_self] at hl' hr'
  exact ⟨hψ.unit h hh,hχ.unit h hh,hl',hr'⟩

include hm

/-- Uniform in every time, amplitude, repetition and ordering, for one
fixed finite collection of detectors and one finite length bound. -/
theorem words (hS : S.Finite) (hc : ∀ B ∈ S, Continuous B.value) (N : ℕ) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z v : ℂ, ∀ L : List Query,
    L.length ≤ N → Admissible S D L →
      ‖word β ρ w h L (prepare ψ χ z v h) -
        Tensor.diagonal (Sharp.projection a ρ j p₁ p₂ h)
          (classical β ρ γ₁ L) (classical β ρ γ₂ L) (prepare ψ χ z v h)‖ < δ := by
  intro δ hδ
  obtain ⟨C,hc₀,hC⟩ := bound hS
  have hc₁ : 0 < C := zero_lt_one.trans_le hc₀
  let M := C^N + C^N
  have hm₀ : 0 < M := by unfold M; positivity
  let ε := min (1/4) (δ / (8*(1+M)))
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he' : 4*((1+M)*ε) < δ := by
    have h : ε ≤ δ / (8*(1+M)) := min_le_right _ _
    linarith only [hδ,(le_div_iff₀ (show 0 < 8*(1+M) by positivity)).mp h]
  let η := ε / (C+1)^N
  have hη : 0 < η := by unfold η; positivity
  have hη' : (C+1)^N * η = ε :=
    mul_div_cancel₀ _ (show (C+1)^N ≠ 0 by positivity)
  filter_upwards [initial hs hd w hb β ρ ψ χ hψ hχ he,
    one_arm q₁.segment w hb β ρ hψ (le_min_iff.mp hm).1 hS hc hη,
    one_arm q₂.segment w hb β ρ hχ (le_min_iff.mp hm).2 hS hc hη]
    with h hi h₁ h₂ z v L hn ha
  have hl := (product_bound w β ρ γ₁ hc₀ hC hη.le h₁ hn ha).trans_eq hη'
  have hr := (product_bound w β ρ γ₂ hc₀ hC hη.le h₂ hn ha).trans_eq hη'
  have hc₂ : |classical β ρ γ₁ L - classical β ρ γ₂ L| ≤ M :=
    (abs_sub _ _).trans (add_le_add (classical_bound β ρ hc₀ hC γ₁ hn ha)
      (classical_bound β ρ hc₀ hC γ₂ hn ha))
  exact (Tensor.estimate (A:=word β ρ w h L) (Sharp.is_projection a ρ j p₁ p₂ h)
    (LinearIsometryEquiv.refl ℂ ↥neutral) hi.1 hi.2.1 (show ε ≤ 1/4 from min_le_left _ _)
    hi.2.2.1 hi.2.2.2 hc₂ hl hr z v).trans_lt he'

#print axioms words
end ADM.Slice.Branch.History
