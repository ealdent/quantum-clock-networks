import Formal.ClockBlindStepCalibrate

/-!
A fixed label assignment with one triple and k four-port blocks realizes any degree-appropriate population witness times a positive step factor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

structure Pattern where
  Ports : Type
  finite : Fintype Ports
  label : Ports → Fin 3

attribute [instance] Pattern.finite

def width (l : Pattern) := Fintype.card l.Ports

def pattern : ℕ → Pattern
  | 0 => ⟨Fin 3,inferInstance,id⟩
  | k+1 => ⟨Fin 2 ⊕ Fin 2 ⊕ (pattern k).Ports,inferInstance,block (pattern k).label⟩

theorem cost (k : ℕ) : width (pattern k) = 4*k+3 := by
  induction k with
  | zero =>
    change Fintype.card (Fin 3) = _
    rw [Fintype.card_fin]
  | succ k ih =>
    change Fintype.card (Fin 2 ⊕ Fin 2 ⊕ (pattern k).Ports) = _
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    unfold width at ih
    omega

def weight (k : ℕ) (t p : ℝ) := PortRead.factor t * damp t p ^ k

theorem base (k : ℕ) :
    Signal (pattern k).label (fun t p => weight k t p * skew p) := by
  induction k with
  | zero => simpa only [weight,pow_zero,mul_one] using triple
  | succ k ih =>
    apply (BlindStep.step ih).agree
    intro t p
    rw [weight,weight,pow_succ]
    ring

theorem universal (k : ℕ) (w : Witness (2*k+4) P) :
    Signal (pattern k).label (fun t p => weight k t p * P.eval p) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨a,Q,g,r⟩ := w.reduce (n:=2) (by omega)
    apply ((base 0).smul a).agree
    intro t p
    rw [r p,g.small,eval_zero]
    ring
  | succ k ih =>
    have u := w.raise (show 2*(k+1)+4 ≤ 2*k+4+2 by omega)
    obtain ⟨a,Q,g,r⟩ := u.reduce (n:=2*k+4) (by omega)
    have v : Signal (pattern (k+1)).label
        (fun t p => damp t p * PortPoly.overlap p * (weight k t p * Q.eval p)) := times (ih g)
    apply (((base (k+1)).smul a).add v).agree
    intro t p
    rw [r p,weight,weight,pow_succ]
    ring

end ClockNetwork.BlindStep
