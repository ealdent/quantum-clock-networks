import ClockFlow.TagParallel
import ClockFlow.LinearMove

/-! When does a matched reference distinguish a command from doing nothing?
The same linear test used for reversible state changes suffices. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I]

def singleOp (X : Operator I) (_ : Unit) := X

theorem single_complete (u : U ∈ unitary (Operator I)) : complete (singleOp U) := by
  simpa [complete,singleOp] using before u

theorem off (P : Operator I) (Q : Operator J) (M : Matrix I J ℂ) :
    report P Q M (singleOp 1)=gap P Q M := by simp [report,singleOp]

theorem bell_off (P : Operator I) :
    report P P (bell I) (singleOp 1)=0 := by
  rw [off,gap_zero]
  exact bell_matches _

theorem signal [Nonempty I] :
    report P P (bell I) (singleOp 1) ≠ report P P (bell I) K ↔
      ∃ l, ¬Commute P (K l) := by
  rw [bell_off,ne_comm,ne_eq,bell_zero,not_forall]

theorem unit_change [Nonempty I] (u : U ∈ unitary (Operator I)) :
    report P P (bell I) (singleOp 1) ≠ report P P (bell I) (singleOp U) ↔
      channel U P≠P := by
  simp only [signal,singleOp,exists_const,ne_eq,fixed u,commute_iff_eq]
  exact ne_comm

theorem selectable_signal [Nonempty I] {D₀ H₀ : Type*}
    (D : D₀ → Operator I) (H : H₀ → Operator I) :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧
      report P P (bell I) (singleOp 1) ≠ report P P (bell I) (singleOp U)) ↔
      ∃ X, X ∈ options D H ∧ ¬Commute X P := by
  rw [← move_test,moves]
  exact exists_congr fun _ => and_congr_right fun u =>
    and_congr_right fun _ => unit_change u.1

theorem no_fit [Nonempty I] [DecidableEq J] {E D : Type*} [Fintype D] [Fintype E]
    {W : D → Operator J} {T : E → Operator J} (w : complete W) (t : complete T)
    (a : ∀ l, Commute Q (W l)) (b : ∀ l, Commute Q (T l))
    (r : Operator J) (m : ∃ l, ¬Commute P (K l)) :
    ¬ (report P P (bell I) (singleOp 1)=remote r Q W ∧
      report P P (bell I) K=remote r Q T) := by
  rintro ⟨o,i⟩
  exact signal.mpr m (o.trans ((no_signal_pair w t a b r).trans i.symm))

end ClockFlow.Tag
