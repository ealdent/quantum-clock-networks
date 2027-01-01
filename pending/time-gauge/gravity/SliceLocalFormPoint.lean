import SliceLocalFormVacuum
import SliceLocalFormSublinear

/-! # A common dense domain of point meters allows only countably many calibrated times -/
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

/-- Readings of unbounded fields on a common dense set of physical inputs.
The output of each point field is a vector, with no temporal or spatial bound.
Locality need only hold near each calibrated time. -/
theorem point_times (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      {J : ↥neutral →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
      {W : ℝ → X → ↥neutral → F} {S : Set ℝ} {U : Set ↥neutral} {L : ℝ},
      Dense U → (∀ r ∈ S, |r| < D) → Fixed J T → 0 < L →
      (∀ v ∈ U, ∀ r ∈ S, ∀ d x, T d (W r x v) = W r (d+x) v) →
      (∀ v ∈ U, ∀ r ∈ S, (J.toContinuousLinearMap†) (W r 0 v) = metric β ρ w h r v) →
      (∀ v ∈ U, ∀ r ∈ S, ∀ᶠ t : ℝ in 𝓝[≠] r, t ∈ S →
        ∀ x, L*|t-r| < chord x 0 → ⟪W r x v,W t 0 v⟫_ℂ = ⟪W t 0 v,W r x v⟫_ℂ) →
      S.Countable := by
  obtain ⟨C,D,hC,hD,hf⟩ := motion_fast w hb β ρ
  refine ⟨D,hD,?_⟩
  filter_upwards [hf,self_mem_nhdsWithin] with h hg hh F _ _ _ J T W S U L hu hS q hL hcov hcal hloc
  have hc := mul_pos hC (show 0 < h from hh)
  refine countable_sublinear (ε:=0) (η:=0) (W:=fun r _ => W r)
    hu (separable_inputs U) (metric_self β ρ w h) q ?_
    (fun r hr => hg r (hS r hr)) hL le_rfl hc.le (by simpa using hc)
    (fun r _ v _ _ => point_sublinear W r v)
  intro v hv r hr
  filter_upwards [hloc v hv r hr] with t ht ht'
  rw [zero_mul]
  exact Match.of_exact (hcov v hv r hr) (ht ht') (hcal v hv r hr) (hcal v hv t ht')
#print axioms point_times

end LocalForm

end ADM.Slice
