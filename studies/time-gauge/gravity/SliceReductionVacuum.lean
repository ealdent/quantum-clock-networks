import SliceReductionEvent

/-! # A local metric subject to the periodic deformation tests cannot track the reduced one -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}
variable {P : ℝ → X → Op F} {b : ℝ}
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

/-- Only the reference reading transforms covariantly. One correct
compressed event there excludes all nearby events at distinct times. -/
theorem vacuum_obstruction (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ {F Ω : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace Ω] [CompactSpace Ω]
      {f : Ω → Frame} {B : V → Readout Ω F} {r : ℝ},
      Tested f B h → SmoothFamily f → Periodic f spatial → |r| < D →
      horizontal r ∈ EU f spatial →
      ∀ {J : ↥neutral →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}, Fixed J T →
      let P := Events.reading f B (TorusSpace.axis 0) (TorusSpace.axis 1)
      Moves J T (P r) → ∀ x, compress J (P r x) = evolved β ρ w h r x 0 1 →
      ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (P t y) ≠ evolved β ρ w h t y 0 1 := by
  obtain ⟨C,D,_,hD,hr⟩ := response w hb β ρ
  refine ⟨D,hD,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with h hg hh F Ω _ _ _ _ _ f B r hB H hp hs ha J T q
  obtain ⟨k,M,hk,_,_,ht,_⟩ := hg.event hB H hp (show 0 < h from hh).ne' ha q
  exact ht r hs (by simpa using hk)
#print axioms vacuum_obstruction

end Reduction

end ADM.Slice
