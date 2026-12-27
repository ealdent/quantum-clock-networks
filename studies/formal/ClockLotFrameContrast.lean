import Formal.ClockLotFrameGame

/-!
Express the lottery advantage as a linear functional on the whole bank. Conjugating the detector matrices is the same as changing all input frames by the common inverse.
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

def evalState (f : I → Mat Lab) : Mat (I → Lab) →ₗ[ℝ] ℝ where
  toFun A := value A f
  map_add' A B := by rw [BlindFrame.value,BlindFrame.pair,add_mul,Matrix.trace_add,Complex.add_re];rfl
  map_smul' c A := by
    rw [BlindFrame.value,BlindFrame.pair,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl

def contrast (G : Game) (p t : ℝ) : Bank G.pattern →ₗ[ℝ] ℝ :=
  ∑ i, G.prob i •
    ((evalState (plain p (BlindStep.date (G.pattern i).label t)) -
      evalState (plain p (-BlindStep.date (G.pattern i).label t))).comp (LinearMap.proj i))

theorem formula (G : Game) (p t : ℝ) (A : Bank G.pattern) :
    contrast G p t A = ∑ i, G.prob i * (
      value (A i) (plain p (BlindStep.date (G.pattern i).label t)) -
      value (A i) (plain p (-BlindStep.date (G.pattern i).label t))) := by
  rw [contrast,LinearMap.sum_apply]
  rfl

theorem evaluate (M : Operator (I → Lab)) (W : Mat Lab) (d : I → ℝ) (p : ℝ) :
    value (changeBasis (repeatOn I W) (mat M)) (plain p d) =
      RayFrame.read M (ShellSign.inputs clock (qubit p) d 0 Wᴴ) := by
  have q := BlindFrame.dual M (repeatOn I W) (RayFrame.joint (plain p d))
  rw [BlindFrame.adjoint,BlindFrame.action] at q
  change (mat (op (RayFrame.joint (plain p d))) * changeBasis (repeatOn I W) (mat M)).trace.re = _ at q
  rw [BinarySign.matrix,Matrix.trace_mul_comm] at q
  rw [BlindFrame.value,BlindFrame.pair,q]
  unfold RayFrame.read ShellSign.inputs BlindFrame.plain
  simp only [zero_add]
  rfl

theorem orbitScore (G : Game) (p t : ℝ) (W : Mat Lab) :
    contrast G p t (act G.pattern W G.bank) = G.yes p t 0 Wᴴ true - G.yes p t 0 Wᴴ false := by
  rw [formula,Game.yes,Game.yes,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_sub]
  change _ * (value (changeBasis _ (mat (G.trial i).reader)) _ -
    value (changeBasis _ (mat (G.trial i).reader)) _) = _
  exact congrArg (fun r => G.prob i * r) (congrArg₂ (·-·)
    (evaluate (G.trial i).reader W (BlindStep.date (G.pattern i).label t) p)
    (evaluate (G.trial i).reader W (-BlindStep.date (G.pattern i).label t) p))

theorem positive (m : R ∈ hull G.pattern G.bank) (g : WinsAt G p t) :
    0 < contrast G p t R := by
  apply keeps m
  intro W h
  rw [orbitScore]
  exact sub_pos.mpr (g 0 Wᴴ (BlindFrame.inverse h))

end ClockNetwork.LotFrame
