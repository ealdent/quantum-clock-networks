import TorusCanonicalShearGateTwin

/-! # A closed loop assembled from fixed wave strokes and shear queries -/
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

variable (J : Reserve E) (R : ℕ) (M : ℕ → Marks) (w : Window u a)
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (j : Fin 5)
  (b : Surface.Trial) (l r : ℝ) (n : ℕ) (L : Marks) (h t : ℝ)


/-- The temporal shifts have opposite signs around a single time-independent TT stroke. -/
def sweep (k : ℕ) : Device :=
  compile J R L w β ρ j h t (number (M n)) l k *
    fixed J R n L b.detector r *
    compile J R L w β ρ j h t (number (M n)) (-l) k

def controls (k : ℕ) : Device :=
  let X := sweep J R M w β ρ j b l r n L h t k
  let Y := fixed J R n L b.standard b.strength
  star (Y*X) * (X*Y)

def budget : ℝ := 4*rate (number (M n)) l

theorem controls_cost {k : ℕ} (hk : 1 ≤ k) :
    Sim (controls J R M w β ρ j b l r n L h t k)
      (unwind (delayedTrial J R M (sampleAt w β ρ j) b l r) (reference J R b) n L h t)
      (budget M l n/k) := by
  have hp := compile_cost J R L w β ρ j h t (number_sa (M n)) l hk
  have hn := compile_cost J R L w β ρ j h t (number_sa (M n)) (-l) hk
  have f := (((hp.mul (fixed_cost J R n L b.detector r)).mul hn).cost
    (fixed_cost J R n L b.standard b.strength))
  rw [show rate (number (M n)) (-l) = rate (number (M n)) l by rw [rate,abs_neg];rfl] at f
  have hc : budget M l n/k = 2*(rate (number (M n)) l/k + 0 +
      rate (number (M n)) l/k + 0) := by unfold budget; ring
  rw [hc]
  simp only [unwind,delayedTrial,delayed,retime,advance,neg_neg,reference,ray]
  exact f

#print axioms controls_cost
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
