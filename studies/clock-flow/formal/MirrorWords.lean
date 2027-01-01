import ClockFlow.MirrorPurify

/-! Products use a fixed assignment to individual commands. No order on the set of settings is assumed. -/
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

def word (F : G → Operator I) (w : List G) := (w.map F).prod

theorem nil (F : G → Operator I) : word F []=1 := rfl

theorem cons (F : G → Operator I) (i : G) (l : List G) :
    word F (i::l)=F i*word F l := rfl

theorem pair (F : G → Operator I) (i j : G) :
    word F [i,j]=F i*F j := by rw [cons,cons,nil,Matrix.mul_one]

theorem allowed (f : ∀ i, F i ∈ unitary (Operator I)) (l : List G) :
    word F l ∈ unitary (Operator I) := by
  induction l with
  | nil => exact (unitary _).one_mem
  | cons i l ih => exact (unitary _).mul_mem (f i) ih

theorem central (h : ∀ i, Commute (F i) R) (l : List G) : Commute (word F l) R := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih => exact (h i).mul_left ih

theorem exchange (h : PhaseLaw.compatible F R) (i : G) (l : List G) :
    F i*word F l*R=word F l*F i*R := by
  induction l with
  | nil => rw [nil,Matrix.one_mul,Matrix.mul_one]
  | cons j l ih =>
    rw [cons,← Matrix.mul_assoc,Matrix.mul_assoc (F i*F j),(central h.1 l).eq,
      ← Matrix.mul_assoc,h.2 i j,Matrix.mul_assoc (F j*F i),← (central h.1 l).eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc (F j) (F i),Matrix.mul_assoc (F j) (F i*word F l),
      ih,← Matrix.mul_assoc,← Matrix.mul_assoc]

end ClockFlow.MirrorOrder
