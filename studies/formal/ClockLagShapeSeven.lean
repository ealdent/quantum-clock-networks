import Formal.ClockLagShapeBounds

/-!
The seven geometric cosine deficits force power fifteen, even with any larger fixed port cap. The angle scale itself can be varied and the whole reader redesigned at that scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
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
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

def ratio (j : Fin 7) := (SevenSteps.value j:ℝ)/64

def quartet : Set ℝ := SevenSteps.family

theorem admissible (j : Fin 7) : ratio j ∈ Set.Icc (1/64:ℝ) 1 := by
  have h : ∀ i, 1 ≤ SevenSteps.value i ∧ SevenSteps.value i ≤ 64 := by decide
  have a : (1:ℝ) ≤ SevenSteps.value j := by exact_mod_cast (h j).1
  have b : (SevenSteps.value j:ℝ) ≤ 64 := by exact_mod_cast (h j).2
  unfold ratio
  constructor <;> linarith

theorem schedule (t : ℝ) :
    steps (Set.range ratio) t = SevenSteps.steps (PortRead.gain t/64) := by
  rw [steps,← Set.range_comp,SevenSteps.steps]
  refine congrArg Set.range ?_
  funext j
  rw [Function.comp_apply,step,SevenSteps.gap,ratio]
  congr 2
  ring

theorem varied (s : Short t) :
    PortRead.gain t/64 ∈ Set.Ioc (0:ℝ) (1/64) :=
  ⟨div_pos (PortRead.gains s.openStep).1 (by norm_num),
    div_le_div_of_nonneg_right (LagPower.cosine s).1.2 (by norm_num)⟩

theorem seven (b : 15 ≤ n) : Rate quartet (Set.range ratio) n 15 := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have h : changes (1/10) [4/5,3/10,3/5] = 3 := by
    norm_num [PortCut.changes,PortCut.side]
  have g : Domain quartet (Set.range ratio) := by
    refine domain d ?_ ⟨_,Set.mem_range_self 0⟩ (Set.finite_range _).isCompact
    rintro _ ⟨j,rfl⟩
    exact ⟨lt_of_lt_of_le (by norm_num) (admissible j).1,(admissible j).2⟩
  have s : Short 1 := ⟨one_pos,by linarith [Real.pi_gt_three]⟩
  have w : ∀ i, LotFrame.Reads quartet (steps (Set.range ratio) 1) i →
      4*changes (1/10) [4/5,3/10,3/5]+3 ≤ i := by
    rw [schedule,h]
    exact fun i => (LotFrame.seven (varied s) i).1.mp
  have v := maximum d g s w (n:=n)
  rw [h] at v
  exact v b

end ClockNetwork.LagShape
