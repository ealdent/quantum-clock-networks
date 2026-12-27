import ClockFlow.RemoteDecision
import ClockFlow.BypassDark

/-! Compare a whole family of coherent commands. The records alone give both necessary conditions. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

def total (K : L → Operator I) := ∑ i, K i

def records (C : G → L → Operator J) (S : Operator J)
    (F : G → L → Operator I) (R : Operator I) :=
  ∀ s t i j, trace (C s i*S*(C t j)ᴴ)=trace (F s i*R*(F t j)ᴴ)

def full (P : G → L → Operator (I × J)) (Y : Operator (I × J))
    (F : G → L → Operator I) (R : Operator I) :=
  ∀ s t i j, forget (P s i*Y*(P t j)ᴴ)=F s i*R*(F t j)ᴴ

def consistent (F : G → L → Operator I) (R : Operator I) :=
  (∀ s, scalarQuiet (archive (F s) R)) ∧
  ∀ s t, total (F s)*R=total (F t)*R

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem reduce (q : full P Y F R) : records P Y F R := by
  intro s t i j
  rw [← Unseen.trace_forget,q]

omit [DecidableEq I] [DecidableEq L] in
theorem labels (c : ∀ s, Sharp (C s)) (q : records C S F R) (s : G) :
    scalarQuiet (archive (F s) R) := by
  intro i j n
  rw [Unseen.built,← q,trace_mul_cycle,
    show (C s j)ᴴ=C s j from ((c s).sharp j).isSelfAdjoint,(c s).orth j i n.symm,
    Matrix.zero_mul,trace_zero]

omit [DecidableEq I] [DecidableEq L] in
theorem unresolved (c : ∀ s, Sharp (C s)) (q : records C S F R) (s t : G) :
    trace (total (F s)*R*(total (F t))ᴴ)=trace S := by
  have h : trace (total (F s)*R*(total (F t))ᴴ)=trace (total (C s)*S*(total (C t))ᴴ) := by
    unfold records at q
    simp only [total,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,q]
  rw [h,show total (C s)=1 from (c s).full,show total (C t)=1 from (c t).full,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

end ClockFlow.Commands
