import Formal.ClockLotFrameInterval

/-!
Tossing an independent fair coin chooses between two finite games. This mixes their response functions without changing the larger port cap.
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

def mix (G H : Game) : Game where
  Index := G.Index ⊕ H.Index
  finite := inferInstance
  trial := Sum.elim G.trial H.trial
  prob := Sum.elim (fun i => G.prob i/2) (fun i => H.prob i/2)
  nonnegative := by
    rintro (i|j)
    · exact div_nonneg (G.nonnegative i) two_pos.le
    exact div_nonneg (H.nonnegative j) two_pos.le
  total := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← Finset.sum_div,G.total,H.total]
    norm_num

theorem cap (g : G.cap n) (h : H.cap n) : (mix G H).cap n := by
  intro i
  change G.Index ⊕ H.Index at i
  cases i with
  | inl j => exact g j
  | inr j => exact h j

theorem fits (g : G.fits) (h : H.fits) : (mix G H).fits := by
  intro i
  change G.Index ⊕ H.Index at i
  cases i with
  | inl j => exact g j
  | inr j => exact h j

theorem yes (G H : Game) (p t a : ℝ) (W : Mat Lab) (s : Bool) :
    (mix G H).yes p t a W s = (G.yes p t a W s + H.yes p t a W s)/2 := by
  simp only [Game.yes,mix,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    div_mul_eq_mul_div,← Finset.sum_div,add_div]

end ClockNetwork.LotSign
