import Formal.ClockLotFrameForm
import Formal.ClockSevenStepsExam

/-!
The unsigned polynomial obstruction applies to the average score of every independent finite lottery. The width is bounded ticket by ticket.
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
open BlindCost (Form project)
open LagMoment (Terms)
variable {F : ℝ → ℝ → ℂ}

def Test (S T : Set ℝ) (n : ℕ) :=
  3 ≤ n ∧ ∃ f, Terms (n-3) f ∧
    ∀ p ∈ S, ∀ t ∈ T, 0 < PortPoly.skew p * f p (PortRead.gain t)

theorem necessary (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (v : T ⊆ Set.Ioo (0:ℝ) π) (c : T.Nonempty) (r : Reads S T n) : Test S T n := by
  obtain ⟨G,k,w⟩ := r
  obtain ⟨F,h,g⟩ := reduction k
  obtain ⟨p,a⟩ := e
  obtain ⟨t,b⟩ := c
  have z : 3 ≤ n := by
    by_contra! j
    exact (g p (s a) t (w p a t b)).ne' (small h j (s a) t)
  obtain ⟨f,u,j⟩ := BlindCost.reduce h
  refine ⟨z,f,u,fun x l y i => ?_⟩
  have q := g x (s l) y (w x l y i)
  rw [j x (s l) y] at q
  exact pos_of_mul_pos_right q (BlindCost.scale_pos (v i)).le

def single (b : Ticket) : Game :=
  ⟨Unit,inferInstance,fun _ => b,fun _ => 1,fun _ => zero_le_one,by simp⟩

theorem one (w : BlindStep.Physical S T n) : Physical S T n := by
  obtain ⟨l,c,M,m,h⟩ := w
  let b : Ticket := ⟨l,M,m.1⟩
  refine ⟨single b,fun _ => c,fun _ => m,fun p a t u v W g => ?_⟩
  have f := h p a t u v W g true
  have z := h p a t u v W g false
  simp only [BatchRead.success,BatchRead.outcome,Bool.false_eq_true,if_true,if_false] at f z
  have e (r : Bool) : (single b).yes p t v W r = b.yes p t v W r := by
    simp [Game.yes,single]
  rw [e,e]
  exact ⟨by change RayFrame.read M (ShellSign.inputs clock (qubit p)
    (-BlindStep.date l.label t) v W) < 1/2;linarith only [z],f⟩

theorem seven {δ : ℝ} (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) (n : ℕ) :
    (Reads SevenSteps.family (SevenSteps.steps δ) n ↔ 15 ≤ n) ∧
    (Physical SevenSteps.family (SevenSteps.steps δ) n ↔ 15 ≤ n) := by
  have k : Reads SevenSteps.family (SevenSteps.steps δ) n → 15 ≤ n := by
    intro r
    by_contra! y
    obtain ⟨_,f,g,q⟩ := necessary SevenSteps.valid ⟨_,(SevenSteps.listed 0).1⟩
      (SevenSteps.short u) ⟨_,Set.mem_range_self 0⟩ r
    exact SevenSteps.excluded g (by omega) u q
  have j (w : 15 ≤ n) := one ((SevenSteps.exact_cost u n).2.mpr w)
  exact ⟨⟨k,fun w => forget (j w)⟩,⟨fun w => k (forget w),j⟩⟩

end ClockNetwork.LotFrame
