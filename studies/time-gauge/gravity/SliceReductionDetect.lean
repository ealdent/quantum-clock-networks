import SliceReductionJet
import SliceReductionSpatial

/-! # A translation-invariant state detects failure of local commutativity -/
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
open NeutralPoint (T_fixed T_range evolvedFull_covariant evolvedFull_selfAdjoint
  evolvedFull siteVelocity evolvedFull_deriv)
set_option synthInstance.maxHeartbeats 420000
set_option maxHeartbeats 2200000

/-- One physical state and one pair of spatial sites suffice for the whole
punctured neighborhood. The last inequality uses the full products, with no
intermediate projection to the invariant space. -/
theorem velocity_witness
    (g : Response (fun t x => evolved β ρ w h t x 0 1) (c*h) D)
    (hc : 0 < c) (hh : 0 < h) (hu : h ≤ 1) (hr : |r| < D) (ha : |r| < a)
    (y : X) (hm : 0 ≤ M) (hn : 0 < N)
    (hA : ∀ z, ‖evolvedFull β ρ w h r z 0 1‖ ≤ M)
    (hB : ‖siteVelocity β ρ w h r y 0 1‖ ≤ N/h) :
    Detected neutral.subtypeₗᵢ (fun z => evolvedFull β ρ w h r z 0 1)
      (siteVelocity β ρ w h r y 0 1) (fun t => evolvedFull β ρ w h t y 0 1) y r h c (c / (8*M*N+c) / (4*π)^3) := by
  have hf := (vacuum_moves β ρ w h r 0 1).jet (x:=y) neutral_fixed
    (fun z => evolvedFull_selfAdjoint β ρ w h r z 0 1)
    (siteVelocity_selfAdjoint β ρ w h ha y 0 1)
    hA hB hc hm hn hh hu (evolvedFull_deriv β ρ w h ha y 0 1)
    (vacuum_velocity g hr ha y) y
  exact hf
#print axioms velocity_witness

end Reduction

end ADM.Slice
