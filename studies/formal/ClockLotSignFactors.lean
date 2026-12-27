import Formal.ClockLotSignBlend

/-!
Two fresh ports per factor suffice with layout randomization. The two terms of the cosine-deficit square can choose different label pairs on different tickets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindStep (Pattern Signal)
open LotFrame (Game Ticket Reads Physical Test)
open LagMoment (Terms)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {d : I → Fin 3} {W : Mat Lab}
variable {G H : Game} {p t a u b : ℝ} {n m k i j : ℕ} {S T : Set ℝ}
variable {f g : ℝ → ℝ → ℝ}

theorem Blend.use (h : Blend n f) (i j : Fin 3) :
    Blend (n+2) (fun t p => BlindStep.rate i j t p * f t p) := by
  induction h with
  | basic c u =>
    apply Blend.basic _ (u.use i j)
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  | add _ _ l r => exact (l.add r).agree (by intros;ring)

theorem Blend.first (h : Blend n f) :
    Blend (n+2) (fun t p => PortPoly.overlap p * PortRead.gain t * f t p) := by
  apply (h.use 0 1).agree
  intro t p
  rw [(BlindStep.number t p).1]
  ring

theorem Blend.second (h : Blend n f) :
    Blend (n+2) (fun t p => PortPoly.overlap p * PortRead.gain t ^ 2 * f t p) := by
  apply (((h.use 0 1).smul 2).add ((h.use 0 2).smul (-1/2))).agree
  intro t p
  have w := (BlindStep.identity t p).1
  unfold BlindStep.damp at w
  linear_combination f t p * w

theorem Blend.monomial (h : Blend n f) (i j : ℕ) (l : i ≤ j) (u : j ≤ 2*i) :
    Blend (n+2*i) (fun t p =>
      PortPoly.overlap p^i * PortRead.gain t^j * f t p) := by
  induction i generalizing j with
  | zero =>
    have q : j=0 := by omega
    simpa only [q,pow_zero,one_mul,Nat.mul_zero,add_zero] using h
  | succ i ih =>
    rw [show n+2*(i+1) = n+2*i+2 by omega]
    by_cases r : j = i+1
    · subst j
      apply (ih i le_rfl (by omega)).first.agree
      intro t p
      rw [pow_succ,pow_succ]
      ring
    apply (ih (j-2) (by omega) (by omega)).second.agree
    intro t p
    have w : PortRead.gain t ^ j = PortRead.gain t ^ (j-2) * PortRead.gain t ^ 2 := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [w,pow_succ (PortPoly.overlap p)]
    ring

end ClockNetwork.LotSign
