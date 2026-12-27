import Formal.ClockLotFrameContrast

/-!
For an invariant ticket the doubly odd part equals twice its original contrast, even for an individual ticket that loses. Sum only after this identity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LotFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open BlindFrame (repeatOn)
open BlindStep (Pattern width)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → Pattern}
variable {U V W : Mat Lab} {p t a : ℝ} {d : I → ℝ}
variable {A B : Bank L}
open BlindFrame (plain value pair)
variable {G : Game} {R : Bank G.pattern}
variable {n : ℕ} {S T : Set ℝ}

theorem mirrored {C : Mat (I → Lab)} (q : Fixed (BlindFrame.group I) C)
    (h : p ∈ Set.Icc (0:ℝ) 1) (d : I → ℝ) (a : ℝ) :
    value C (ShellSign.inputs clock (qubit (1-p)) d a BlindFrame.frame) =
      value C (plain p (-d)) := by
  obtain ⟨Q,x,u⟩ := OddFlip.swap (OddFlip.reflects h.1 h.2) 0 a (I:=I)
  have v := u BlindFrame.frame (-d)
  rw [neg_neg] at v
  rw [← v,BlindFrame.no_origin q (OddFlip.together BlindFrame.allowed x)]

theorem twice {C : Mat (I → Lab)} (q : Fixed (BlindFrame.group I) C)
    (h : p ∈ Set.Icc (0:ℝ) 1) (l : I → Fin 3) (t : ℝ) :
    BlindFrame.signal C l p t = 2 * (value C (plain p (BlindStep.date l t)) -
      value C (plain p (-BlindStep.date l t))) := by
  have b : 1-p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [BlindFrame.signal,BlindFrame.antisym,← (BlindFrame.view l h t).1,
    ← (BlindFrame.view l h t).2,← (BlindFrame.view l b t).1,← (BlindFrame.view l b t).2,
    BlindFrame.no_origin q BlindFrame.allowed,BlindFrame.no_origin q BlindFrame.allowed,
    mirrored q h,mirrored q h,neg_neg]
  ring

def FixedBank (G : Game) (R : Bank G.pattern) :=
  ∀ j, Fixed (BlindFrame.group (G.pattern j).Ports) (R j)

def odd (G : Game) (R : Bank G.pattern) (p t : ℝ) :=
  ∑ i, G.prob i * BlindFrame.signal (R i) (G.pattern i).label p t

theorem signal (q : FixedBank G R) (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    odd G R p t = 2 * contrast G p t R := by
  rw [odd,formula,Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [twice (q i) h,mul_left_comm]

theorem common (G : Game) :
    ∃ R : Bank G.pattern, FixedBank G R ∧ ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ t,
      WinsAt G p t → 0 < odd G R p t := by
  obtain ⟨B,m,q⟩ := fixed G.pattern G.bank
  exact ⟨B,q,fun p h t w => by rw [signal q h];exact mul_pos two_pos (positive m w)⟩

end ClockNetwork.LotFrame
