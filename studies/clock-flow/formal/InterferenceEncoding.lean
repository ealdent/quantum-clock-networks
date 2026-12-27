import ClockFlow.InterferenceCross

/-! Allow an arbitrary separate unitary change of answer basis for each command. -/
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

def encode (P : Operator L) (K : L → Operator I) (i : L) := ∑ j, P i j • K j

omit [DecidableEq L] [DecidableEq I] in
theorem rotate (K T : L → Operator I) (R : Operator I) (P Q : Operator L) :
    cross (encode P K) (encode Q T) R=P * cross K T R * Qᴴ := by
  ext i j : 1
  simp only [cross,of_apply,encode,conjTranspose_sum,conjTranspose_smul,
    Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    Matrix.mul_apply,conjTranspose_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact mul_comm _ _

omit [DecidableEq L] [DecidableEq I] in
theorem all_entries (K T : L → Operator I) (R : Operator I) :
    (∑ i, ∑ j, cross K T R i j)=trace (total K*R*(total T)ᴴ) := by
  simp only [cross,of_apply,total,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  rw [sum_comm]

omit [DecidableEq L] in
theorem shared (k : Sharp K) (t : Sharp T) (r : GroundRelation.density R) :
    ∑ i, ∑ j, cross K T R i j=1 := by
  rw [all_entries,show total K=1 from k.full,show total T=1 from t.full,
    conjTranspose_one,Matrix.one_mul,Matrix.mul_one,r.2]

end ClockFlow.Interference
