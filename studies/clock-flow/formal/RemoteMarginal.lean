import ClockFlow.SeparatedAcross

/-! Forgetting a local answer fixes the visible density even when the joint input is mixed. -/
noncomputable section
namespace ClockFlow.Remote
open Matrix Finset Conserving
open Order (archive gram branches preserves)
open Tag (ket complete balance)
open Partition (branch unread)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R B A : Operator I} {S : Operator (I × J)}
  {K : L → Operator I} {W : L → Operator J} {H : D → Operator I}
  {F : G → L → Operator I} {V : G → L → Operator J}

omit [DecidableEq L] in
theorem sum_products (w : complete W) (I : Type*) [Fintype I] [DecidableEq I] :
    ∑ i, (remote I (W i))ᴴ*remote I (W i)=1 := by
  have t : ∑ i, ((1:Operator I) ⊗ₖ ((W i)ᴴ*W i))=
      (1:Operator I) ⊗ₖ (∑ i, (W i)ᴴ*W i) := by
    ext a b : 1
    simp only [Matrix.sum_apply,kroneckerMap_apply,mul_sum]
  simp only [remote,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
  rw [t,show ∑ i, (W i)ᴴ*W i=1 from w,one_kronecker_one]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
omit [Fintype I] in
theorem distribute (Y : L → Operator (I × J)) : (∑ i, forget (Y i))=forget (∑ i, Y i) := by
  ext a b : 1
  simp only [forget,of_apply,Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq L] in
theorem unchanged (w : complete W) (S : Operator (I × J)) :
    ∑ i, forget (remote I (W i)*S*(remote I (W i))ᴴ)=forget S := by
  simp_rw [Matrix.mul_assoc,Separated.slide,Matrix.mul_assoc]
  rw [distribute,← Matrix.mul_sum,sum_products w I,Matrix.mul_one]

omit [DecidableEq L] in
theorem required (w : complete W)
    (h : ∀ i, forget (remote I (W i)*S*(remote I (W i))ᴴ)=K i*R*(K i)ᴴ) :
    unread K R=forget S := by
  rw [← unchanged w S]
  exact sum_congr rfl fun i _ => (h i).symm

omit [DecidableEq L] in
theorem density (k : complete K) (r : GroundRelation.density R) :
    GroundRelation.density (unread K R) := by
  classical
  refine ⟨nonneg_iff_posSemidef.mp (Partition.source_of k r).total,?_⟩
  have e := (Partition.mute_ok k r).2
  rw [Partition.muted,trace_blockDiagonal] at e
  rw [unread,trace_sum]
  exact e

end ClockFlow.Remote
