import SliceBranchMeter
import TorusGravitonSampleSeparation

/-! # Distinct momentum launches have asymptotically orthogonal histories -/
noncomputable section
namespace ADM.Slice.Branch
open Filter Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.Motion
open Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (signal reading_exact datum_momentum)
open Quantum.Osgood (UniformZero packetState shearP shearP_canonical)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

variable {s c a p p₁ p₂ T ε T₁ T₂ ε₁ ε₂ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

variable {x y : ℝ → ℝ → ↥neutral}

/-- Both times may vary independently with h. The same approximate
eigenvector estimates used for the clock also separate the two histories. -/
theorem cross_time (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (w : Window u a) (ρ : TorusQuantum.Width) (hD : D ≤ min T₁ T₂)
    (hx : ∀ h > 0, ∀ t, ‖x h t‖ = 1) (hy : ∀ h > 0, ∀ t, ‖y h t‖ = 1)
    (h₁ : UniformZero (𝓝[>] 0) D (fun h t =>
       ‖meter a ρ j p₁ p₂ h (x h t) - ((1/2 + Readout.pointer u a γ₁ j t/2 : ℝ) : ℂ) • x h t‖))
    (h₂ : UniformZero (𝓝[>] 0) D (fun h t =>
       ‖meter a ρ j p₁ p₂ h (y h t) - ((-1/2 + Readout.pointer u a γ₂ j t/2 : ℝ) : ℂ) • y h t‖)) :
    ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r t : ℝ, |r| ≤ D → |t| ≤ D →
      ‖⟪x h r,y h t⟫_ℂ‖ < δ := by
  intro δ hδ
  have hp : (0:ℝ) < 3/4*δ/2 := by positivity
  filter_upwards [self_mem_nhdsWithin,h₁ _ hp,h₂ _ hp] with h hh ht₁ ht₂ r t hr ht
  have hg := gap q₁ q₂ w (hr.trans (le_min_iff.mp hD).1) (ht.trans (le_min_iff.mp hD).2)
  have ho := Osgood.Pair.Sample.overlap (hermitian a ρ j p₁ p₂ h) (hx h hh r) (hy h hh t)
    (1/2 + Readout.pointer u a γ₁ j r/2) (-1/2 + Readout.pointer u a γ₂ j t/2)
  rw [abs_sub_comm] at ho
  apply (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 3/4)).mp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg.trans (le_abs_self _)) (norm_nonneg _))
    (ho.trans_lt ?_)
  simpa only [abs_norm,add_halves] using add_lt_add (ht₁ r hr) (ht₂ t ht)

/-- This works with independently localized inputs and even distinct frame
parameters. The width is common to give a single physical meter. -/
theorem orthogonal (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
    (hp : p₁ ≠ p₂) :
    ∃ D : ℝ, 0 < D ∧ D ≤ min T₁ T₂ ∧
      ∀ (w : Window u a) (_ : WaveBounds u a) (β₁ β₂ : ScaleTT.Frame)
        (ρ : TorusQuantum.Width) (ψ₁ ψ₂ : ℝ → ↥neutral),
        Localized (label β₁ ρ γ₁ 0) ψ₁ → Localized (label β₂ ρ γ₂ 0) ψ₂ →
        ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r t : ℝ, |r| ≤ D → |t| ≤ D →
          ‖⟪packetState β₁ ρ w ψ₁ h r,packetState β₂ ρ w ψ₂ h t⟫_ℂ‖ < δ := by
  obtain ⟨D,hpos,hD,h₁,h₂⟩ := strong q₁ q₂ hp
  refine ⟨D,hpos,hD,fun w hb β₁ β₂ ρ ψ₁ ψ₂ hψ₁ hψ₂ => ?_⟩
  exact cross_time q₁ q₂ w ρ hD
    (fun h hh t => Osgood.packetState_norm (α := label β₁ ρ γ₁) hψ₁ hh t)
    (fun h hh t => Osgood.packetState_norm (α := label β₂ ρ γ₂) hψ₂ hh t)
    (h₁ w hb β₁ ρ ψ₁ hψ₁) (h₂ w hb β₂ ρ ψ₂ hψ₂)

#print axioms cross_time
#print axioms orthogonal
end ADM.Slice.Branch
