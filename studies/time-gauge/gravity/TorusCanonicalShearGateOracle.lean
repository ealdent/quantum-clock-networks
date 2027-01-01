import TorusCanonicalShearGateComparePulse

/-! # Compiling the sampled gravity pulse into physical oracle calls -/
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

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}


/-- A call to the chart evolution, a fixed physical shear pulse, and the inverse evolution.
The pulse area in the middle does not depend on the duration or the launch. -/
def query (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h t r : ℝ) (x : ↥neutral) : ↥neutral :=
  let G := clockU (atPlanck β h) ρ w t
  G.symm (pulse a ρ j h (r*h/a) (G x))

theorem query_eq (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (j : Fin 5) {h : ℝ} (hh : h ≠ 0) (t r : ℝ) (x : ↥neutral) :
    query w β ρ j h t r x = kick r (sampleAt w β ρ j h t) x := by
  have ha := w.pos.ne'
  unfold query sampleAt
  rw [← Kick.observe_kick,observe_apply,pulse_eq_kick,show a*(r*h/a)/h = r by field_simp]

/-- Waves are driven only by a fixed finite neutral generator. -/
def compile (J : Reserve E) (R : ℕ) (L : Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h t : ℝ) (B : WaveOp) (l : ℝ) (k : ℕ) : Device :=
  simulation (sampleAt w β ρ j h t) (carrierOp J R L B).val l k

theorem compile_eq (J : Reserve E) (R : ℕ) (L : Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    {h : ℝ} (hh : h ≠ 0) (t : ℝ) {B : WaveOp} (hb : IsSelfAdjoint B) (l : ℝ) (k : ℕ)
    (v : Port) :
    compile J R L w β ρ j h t B l k v =
      program (query w β ρ j h t) (fun r => kick r (carrierOp J R L B).val) l k v := by
  have hq : query w β ρ j h t = fun r x => kick r (sampleAt w β ρ j h t) x :=
    funext fun r => funext (query_eq w β ρ j hh t r)
  rw [hq]
  exact (program_eq (sampleAt_sa w β ρ j h t) (carrierOp_self J R L B hb) l k v).symm

def rate (B : WaveOp) (l : ℝ) : ℝ := price (max 1 (|l|/2 * ‖B‖))

theorem compile_cost (J : Reserve E) (R : ℕ) (L : Marks) (w : Window u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
    (h t : ℝ) {B : WaveOp} (hb : IsSelfAdjoint B) (l : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Sim (compile J R L w β ρ j h t B l k)
      (kick l (jointOp J R L (sampleAt w β ρ j h t) B)) (rate B l/k) := by
  have hY := sampleAt_sa w β ρ j h t
  refine ⟨simulation_unit _ _ _ _,kick_unitary _ (jointOp_sa hY hb),fun x => ?_⟩
  exact simulation_error hY (carrierOp_self J R L B hb)
    ((sampleAt_norm _ _ _ _ _ _).trans (le_max_left _ _))
    ((mul_le_mul_of_nonneg_left (carrierOp_norm J R L B)
      (show 0 ≤ |l|/2 by positivity)).trans (le_max_right _ _)) hk x

#print axioms query_eq
#print axioms compile_eq
#print axioms compile_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
