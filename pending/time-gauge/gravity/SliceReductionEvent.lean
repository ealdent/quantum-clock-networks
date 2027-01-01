import SliceReductionCount

/-! # Application to metric measurements selected by the deformation tests -/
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

theorem Response.event (g : Response G c D) :
    ∀ {F Ω : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace Ω] [CompactSpace Ω]
    {f : Ω → Frame} {B : V → Readout Ω F} {h : ℝ} {b : ℝ},
    Tested f B h → SmoothFamily f → Periodic f spatial → h ≠ 0 →
    horizontal b ∈ EU f spatial →
    ∀ {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}, Fixed J T →
    let P := Events.reading f B (TorusSpace.axis 0) (TorusSpace.axis 1)
    ∃ k M : ℝ, 0 < k ∧ 0 < M ∧
      (∀ t, |t-b| < k → horizontal t ∈ EU f spatial) ∧
      (∀ (r : ℝ), |r| < D → |r-b| < k → Moves J T (P r) →
        ∀ x, compress J (P r x) = G r x →
          ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (P t y) ≠ G t y) ∧
      ((∀ r, r ∈ accurate G J P D b k → Moves J T (P r)) →
        Nonempty (↥(accurate G J P D b k) ↪ Fin (⌊2*D/gap c k M⌋₊+1))) := by
  intro F Ω _ _ _ _ _ f B h b hB H hp hh ha J T q
  obtain ⟨k,M,hL,hs⟩ := hB.local_reading H hp hh ha (TorusSpace.axis 0) (TorusSpace.axis 1)
  exact ⟨k,M,hL.speed,hL.size,hs,fun _ hr hkr m _ hx =>
    g.eventually_wrong hr q m hL hkr hx,fun m => g.capacity q m hL⟩
#print axioms Response.event

end Reduction

end ADM.Slice
