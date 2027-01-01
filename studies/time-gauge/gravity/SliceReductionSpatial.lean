import SliceReductionDistance
import SliceReductionPersist
import SliceSiteResponse
import SliceReductionVacuum

/-! # Physical inputs are the fixed points of the Fock translations -/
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

theorem neutral_fixed : Fixed neutral.subtypeₗᵢ NeutralPoint.T :=
  ⟨T_fixed,T_range⟩

theorem vacuum_moves (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (h t : ℝ) (i k : I) :
    Moves neutral.subtypeₗᵢ NeutralPoint.T (fun x => evolvedFull β ρ w h t x i k) := by
  intro d x v
  rw [evolvedFull_covariant,neutral_fixed.stable]
#print axioms neutral_fixed
#print axioms vacuum_moves

end Reduction

end ADM.Slice
