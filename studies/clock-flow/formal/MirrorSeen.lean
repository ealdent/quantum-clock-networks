import ClockFlow.MirrorAlgebra

/-! The resident retains the system and every notebook register. Transpose the order of indices only to put the discarded subsystem last. -/
noncomputable section
namespace ClockFlow.MirrorOrder
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight balance ket)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B : Operator I} {C E : Operator J}
  {F : G → Operator I} {Z : G → Operator J}

open Unseen (block)
open Answer (dot)

def seen (Y : Operator ((I × J) × L)) : Operator (I × L) :=
  Matrix.of fun x y => forget (block Y x.2 y.2) x.1 y.1

omit [DecidableEq I] [DecidableEq J] [Fintype I] [DecidableEq L] [Fintype L] in
theorem slice (Y : Operator ((I × J) × L)) (a b : L) :
    block (seen Y) a b=forget (block Y a b) := rfl

omit [DecidableEq I] [DecidableEq L] in
theorem trace_pair (X Y : Operator (I × L)) :
    trace (X*Y)=∑ a, ∑ b, trace (block X a b*block Y b a) := by
  rw [← Unseen.trace_blocks]
  apply sum_congr rfl
  intro a _
  simp only [trace,diag_apply,block,of_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq L] in
theorem only_here (Y W : Operator ((I × J) × L)) (T : Operator (I × L))
    (h : ∀ a b, block W a b=here J (block T a b)) :
    dot (seen Y) T=dot Y W := by
  rw [dot,dot,trace_pair,trace_pair]
  congr 1
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [slice,h,← right,Unseen.trace_forget]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem range_blocks (T : L → Operator I) (a b : L) :
    block (Coherence.rangeTest T) a b=T a*(T b)ᴴ := by
  ext i j : 1
  rfl

end ClockFlow.MirrorOrder
