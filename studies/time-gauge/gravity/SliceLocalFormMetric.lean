import SliceLocalFormBudget
import SliceReductionPhysical

/-! # The physical vacuum metric supplies a response on a separable space -/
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

theorem separable_inputs (A : Set ↥neutral) : IsSeparable A := by
  letI hSpace : SeparableSpace Space := by
    apply isSeparable_univ_iff.mp
    have h := ((Set.countable_range (AntiWick.basis AllMode)).isSeparable.span (R:=ℂ)).closure
    have hc : closure (↑(Submodule.span ℂ (Set.range (AntiWick.basis AllMode))) : Set Space) =
        Set.univ := by
      change (↑(Submodule.span ℂ (Set.range (AntiWick.basis AllMode))).topologicalClosure :
        Set Space) = Set.univ
      rw [(AntiWick.basis AllMode).dense_span]
      rfl
    exact hc ▸ h
  letI : SecondCountableTopology Space := UniformSpace.secondCountable_of_separable Space
  letI : SecondCountableTopology ↥neutral := by
    exact Topology.IsEmbedding.secondCountableTopology (f:=fun x : ↥neutral => (x.val : Space)) Topology.IsEmbedding.subtypeVal
  exact IsSeparable.of_separableSpace A

def metric (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) :
    Op ↥neutral := evolved β ρ w h t 0 0 1

theorem metric_self (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ) :
    IsSelfAdjoint (metric β ρ w h t) := by
  unfold metric
  rw [← evolvedFull_compress]
  exact compress_selfAdjoint _ (evolvedFull_selfAdjoint _ _ _ _ _ _ _ _)

theorem into_fast {G : ℝ → X → Op E} {V : Op E}
    (g : Response G c D) (hr : |r| < D) (y : X) (hd : HasDerivAt (fun t => G t y) V r)
    (hv : IsSelfAdjoint V) {b : ℝ} (hb : b < c) :
    Fast (fun t => G t y) b r :=
  ⟨V,hd,hv,hb.trans_le (g.velocity hr y hd)⟩

theorem motion_fast (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ r : ℝ, |r| < D → Fast (metric β ρ w h) (C*h) r := by
  obtain ⟨c,D,hc,hD,hs⟩ := response w hb β ρ
  refine ⟨c/2,min D a,by positivity,lt_min hD w.pos,?_⟩
  filter_upwards [hs] with h g r hr
  obtain ⟨hr',ha⟩ := lt_min_iff.mp hr
  exact into_fast g hr' 0 (evolved_deriv β ρ w h ha 0 0 1)
    (compress_selfAdjoint _ (siteVelocity_selfAdjoint β ρ w h ha 0 0 1))
    (show c/2*h < c*h by linarith [g.pos])
#print axioms separable_inputs
#print axioms metric_self
#print axioms into_fast
#print axioms motion_fast

end LocalForm

end ADM.Slice
