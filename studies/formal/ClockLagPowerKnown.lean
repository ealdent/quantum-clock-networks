import Formal.ClockLagPowerControl

/-!
A single calibrated layout has a nonvanishing scale after factoring out the kth power of one minus cosine and the signed triple prefactor.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagPower
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}

def pattern : ℕ → BlindStep.Pattern
  | 0 => ⟨Fin 3,inferInstance,id⟩
  | k+1 => ⟨Fin 2 ⊕ (pattern k).Ports,inferInstance,BlindStep.put 0 1 (pattern k).label⟩

theorem width (k : ℕ) : BlindStep.width (pattern k) = 2*k+3 := by
  induction k with
  | zero => exact Fintype.card_fin 3
  | succ k ih =>
    change Fintype.card (Fin 2 ⊕ (pattern k).Ports) = _
    rw [Fintype.card_sum,Fintype.card_fin]
    unfold BlindStep.width at ih
    omega

theorem idle (k : ℕ) :
    BlindStep.Signal (pattern k).label (fun t p => PortRead.factor t * skew p) := by
  induction k with
  | zero => exact BlindStep.triple
  | succ _ ih => exact ih.skip 0 1

def amplitude (k : ℕ) (t : ℝ) := PortRead.factor t * PortRead.gain t ^ k

theorem tune (w : Witness (2*k+4) P) :
    Ready (pattern k).label (fun t p => amplitude k t * P.eval p) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨a,Q,g,r⟩ := w.reduce (n:=2) (by omega)
    apply (prepare ((idle 0).smul a)).agree
    intro t p
    rw [r p,g.small,eval_zero,amplitude]
    ring
  | succ k ih =>
    have u := w.raise (show 2*(k+1)+4 ≤ 2*k+4+2 by omega)
    obtain ⟨a,Q,g,r⟩ := u.reduce (n:=2*k+4) (by omega)
    have y := (prepare ((idle (k+1)).smul a)).attenuate (k+1)
    have v : Ready (pattern (k+1)).label
        (fun t p => PortRead.gain t * overlap p * (amplitude k t * Q.eval p)) := (ih g).use
    apply (y.add v).agree
    intro t p
    rw [r p,amplitude,amplitude,pow_succ]
    ring

def floorRate (k : ℕ) := (2/Real.sqrt 3) * (1/(16*8^k))

theorem floor_pos (k : ℕ) : 0 < floorRate k := by unfold floorRate;positivity

theorem achieved (s : Short t) (k : ℕ) :
    floorRate k * t^(2*k+3) ≤ amplitude k t := by
  have a := mul_le_mul_of_nonneg_left (attenuation s k).1
    (show 0 ≤ 2/Real.sqrt 3 by positivity)
  rw [floorRate,mul_assoc]
  refine a.trans (le_of_eq ?_)
  rw [amplitude,PortRead.factor,BlindCost.scale]
  ring

end ClockNetwork.LagPower
