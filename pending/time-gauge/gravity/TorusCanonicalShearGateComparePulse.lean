import TorusCanonicalShearGateProgram
import TorusCanonicalShearGateReaction

/-! # Error bookkeeping with one reusable qubit -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

abbrev Port := Ports ↥neutral
abbrev Device := Op Port
abbrev start := ADM.Slice.Block.J ↥neutral ↥neutral
variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}


def asGate (h : D ∈ unitary Device) : Gate Port where
  toFun := D
  invFun := (star D : Device)
  left_inv x := by rw [← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp h).1];rfl
  right_inv x := by rw [← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp h).2];rfl
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := D.norm_map_iff_adjoint_comp_self.mpr (by
    rw [← ContinuousLinearMap.star_eq_adjoint];exact (unitary.mem_iff.mp h).1)

structure Sim (D : Device) (P : End) (e : ℝ) : Prop where
  unit : D ∈ unitary Device
  target : P ∈ unitary End
  error : ∀ x : ↥neutral, ‖D (start x) - start (P x)‖ ≤ e*‖x‖

theorem Sim.norm (f : Sim D P e) (v : Port) : ‖D v‖ = ‖v‖ := (asGate f.unit).norm_map v

theorem Sim.mul (f : Sim D P e) (g : Sim D' Q e') :
    Sim (D*D') (P*Q) (e+e') := by
  refine ⟨(unitary _).mul_mem f.unit g.unit,(unitary _).mul_mem f.target g.target,fun x => ?_⟩
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,add_mul,add_comm (e*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D (start (Q x))) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub,f.norm]; exact g.error x
  · simpa only [apply_norm g.target] using f.error (Q x)

private theorem adj {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {U : Op G} (h : U ∈ unitary (Op G)) : star U ∈ unitary (Op G) := by
  rw [unitary.mem_iff]
  erw [star_star U]
  exact And.symm (unitary.mem_iff.mp h)

theorem Sim.adjoint (f : Sim D P e) : Sim (star D) (star P) e := by
  refine ⟨adj f.unit,adj f.target,fun x => ?_⟩
  have k := f.error ((star P : End) x)
  rw [← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp f.target).2,
    ContinuousLinearMap.one_apply,apply_norm (adj f.target)] at k
  rw [← f.norm,map_sub,← ContinuousLinearMap.mul_apply,(unitary.mem_iff.mp f.unit).2,
    ContinuousLinearMap.one_apply,norm_sub_rev]
  exact k

theorem Sim.cost (f : Sim D P e) (g : Sim D' Q e') :
    Sim (star (D'*D)*(D*D')) (star (Q*P)*(P*Q)) (2*(e+e')) := by
  simpa only [two_mul,add_comm e' e] using (g.mul f).adjoint.mul (f.mul g)

#print axioms Sim.cost
#print axioms Sim.adjoint
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
