import SliceLocalFormMetric

/-! # A necessary resolution cost in the vacuum model -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
open Quantum
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (WaveBounds)
open AntiWick.Infinite (neutral Space End)
open NeutralPoint (evolved)
open ContinuousMeter (SmoothFamily Readout)
open Events (reading Tested Local)
open TorusSpace (axis)
variable {s c₀ a h : ℝ} {u : Atlas s c₀}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
open AntiWick.Infinite (AllMode)
open NeutralPoint (evolvedFull_selfAdjoint evolvedFull_compress)
variable {D L ε η K c : ℝ}
  {G₀ : ℝ → X → Op ↥neutral}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
variable {J₀ : ↥neutral →ₗᵢ[ℂ] F} {W₀ : ℝ → ℝ → X → ↥neutral → F} {U₀ : Set ↥neutral}

/-- The entire input domain obeys the indicated subcritical resolution
budget at only countably many calibrated epochs. Constants C,D are fixed
before h, the comparison space, the domain and the instrument are chosen. -/
theorem vacuum_budget (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      {J : ↥neutral →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
      {W : ℝ → ℝ → X → ↥neutral → F} {S : Set ℝ} {U : Set ↥neutral}
      {L K ε η : ℝ}, Dense U → (∀ r ∈ S, |r| < D) → Fixed J T →
      (∀ v ∈ U, LocalOn J T (metric β ρ w h) W L (ε*‖v‖^2) (η*‖v‖^2) S v) →
      0 < L → 0 ≤ ε → 2*(4*π*L)^3*K^2 + ε + η ≤ C*h →
      {r ∈ S | ∀ v ∈ U, v ≠ 0 → Budget W (K*‖v‖) v r}.Countable := by
  obtain ⟨C,D,hC,hD,hf⟩ := motion_fast w hb β ρ
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with h hg hh F _ _ _ J T W S U L K ε η hu hS q hl hL hε hk
  have hx := countable_budget hu (separable_inputs U) (metric_self β ρ w h)
    q hl hL hε (mul_pos hC (show 0 < h from hh)).le hk
  apply hx.mono
  rintro r ⟨hr,hu'⟩
  exact ⟨hr,hg r (hS r hr),hu'⟩
#print axioms vacuum_budget

end LocalForm

end ADM.Slice
