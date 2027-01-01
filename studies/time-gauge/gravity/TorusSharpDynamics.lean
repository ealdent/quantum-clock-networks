import TorusSharpRecover
import TorusSharpCenter
import TorusSharpVelocity

/-! # The forced solution stays on the physically scaled graph in either time direction -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

variable {d κ : ℝ} {L : Op D} {A : Path ↥neutral}
  {B : ℝ → ↥neutral →L[ℂ] ↥neutral}

structure Evolves (A : Path ↥neutral) (κ : ℝ) (L : Op D) (d : ℝ)
    (B : ℝ → ↥neutral →L[ℂ] ↥neutral) : Prop where
  nonzero : d ≠ 0
  symmetric : NormalField.Sym j L
  continuous : Continuous B
  stable : ∀ t, ∀ v ∈ graph L,
    (A.generator κ t v.1, A.generator κ t v.2 + (d:ℂ)⁻¹ • B t v.1) ∈ graph L

def physicalGraph (L : Op D) (d : ℝ) : Submodule ℂ (↥neutral × ↥neutral) :=
  (graph L).comap (LinearMap.prod (LinearMap.fst ℂ _ _)
    ((d:ℂ)⁻¹ • LinearMap.snd ℂ _ _))

theorem physicalGraph_closed (L : Op D) (d : ℝ) :
    IsClosed (physicalGraph L d : Set (↥neutral × ↥neutral)) :=
  (graph_closed L).preimage (show Continuous (fun p : ↥neutral × ↥neutral =>
    (p.1,(d:ℂ)⁻¹ • p.2)) from continuous_fst.prodMk (continuous_const.smul continuous_snd))

namespace Evolves
variable (law : Evolves A κ L d B)
include law

/-- Duhamel evolution in physical units for the second component of the graph. -/
theorem advance (r : ℝ) (hx : Scaled L d x y) :
    ∃ Y : ℝ → ↥neutral, Y r = y ∧ ∀ t,
      Scaled L d (A.U κ r t x) (Y t) ∧
      HasDerivAt Y (A.generator κ t (Y t) + B t (A.U κ r t x)) t ∧
      ∀ C : ℝ, (∀ z ∈ uIcc r t, ‖B z‖ ≤ C) →
        ‖Y t - A.U κ r t y‖ ≤ |t-r| * C * ‖x‖ := by
  refine propagate_pair_bound (physicalGraph L d) (physicalGraph_closed L d)
    A κ r B law.continuous ?_ hx
  intro t v hv
  have hs := law.stable t (v.1,(d:ℂ)⁻¹ • v.2) hv
  change (A.generator κ t v.1,
    (d:ℂ)⁻¹ • (A.generator κ t v.2 + B t v.1)) ∈ graph L
  rw [smul_add,← map_smul]
  exact hs

theorem iff_domain (r t : ℝ) (x : ↥neutral) :
    (∃ y, (A.U κ r t x,y) ∈ graph L) ↔ ∃ y, (x,y) ∈ graph L := by
  have move (s t : ℝ) (v : ↥neutral) (hv : ∃ w, (v,w) ∈ graph L) :
      ∃ w, (A.U κ s t v,w) ∈ graph L := by
    obtain ⟨w,hw⟩ := hv
    have hs := (scaled_iff (L:=L) (x:=v) (y:=(d:ℂ) • w) law.nonzero).mpr ⟨w,hw,rfl⟩
    obtain ⟨Y,_,hY⟩ := law.advance s hs
    exact ⟨_,(hY t).1⟩
  refine ⟨fun h => ?_,move r t x⟩
  simpa only [A.U_inverse] using move t r (A.U κ r t x) h

#print axioms advance
#print axioms iff_domain
end Evolves
#print axioms physicalGraph_closed

end ADM.Quantum.Sharp.Free
