import ClockFlow.InterferenceRotate
import ClockFlow.PairedCopies

/-! A controlled exchange of the two notebooks has expectation equal to the squared off-diagonal entries. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Answer (dot)
open Paired (gate gate_herm gate_cubic gate_trace)

abbrev Pair (L : Type*) := (Bool × L) × (Bool × L)

def differs (x : Pair L) := x.1.1≠x.2.1
instance decDiffers : DecidablePred (differs (L:=L)) :=
  fun x => inferInstanceAs (Decidable (x.1.1≠x.2.1))

def swapTest (L : Type*) [DecidableEq L] : Operator (Pair L) :=
  Coherence.fromSign (gate Prod.swap differs)

omit [DecidableEq L] [Fintype L] in
theorem twice : Function.Involutive (Prod.swap : Pair L → Pair L) := fun _ => rfl

omit [DecidableEq L] [Fintype L] in
theorem stable (x : Pair L) : differs x.swap ↔ differs x := ne_comm

theorem swap_ok : Recall.effect (swapTest L) :=
  Coherence.usable (gate_herm twice stable) (gate_cubic twice stable)

omit [DecidableEq L] [Fintype L] in
theorem entry {X : Operator (Bool × L)} (h : X.IsHermitian) (i j : Bool × L) :
    (X j i * X i j).re=Complex.normSq (X i j) := by
  have a : X j i=star (X i j) := (congrFun (congrFun h.eq j) i).symm
  rw [a]
  simpa using congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z:=X i j)).symm

theorem swap_score {X : Operator (Bool × L)} (x : GroundRelation.density X) :
    dot (X ⊗ₖ X) (swapTest L)=
      1/2+∑ i, ∑ j, Complex.normSq (X (true,i) (false,j)) := by
  rw [swapTest,Paired.sign_dot (Paired.duplicate x),gate_trace]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,differs,ne_eq,not_true_eq_false,
    Bool.true_eq_false,Bool.false_eq_true,not_false_eq_true,if_true,if_false,
    Prod.swap_prod_mk,kroneckerMap_apply,sum_const_zero,zero_add,add_zero]
  have c : (∑ i, ∑ j, Complex.normSq (X (false,i) (true,j)))=
      ∑ i, ∑ j, Complex.normSq (X (true,i) (false,j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← entry x.1.isHermitian,← entry x.1.isHermitian,mul_comm]
  simp_rw [entry x.1.isHermitian]
  rw [c]
  ring

end ClockFlow.Interference
