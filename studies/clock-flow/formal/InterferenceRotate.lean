import ClockFlow.InterferenceBook

/-! Changing the answer basis is an isometry on the complete output. -/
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

open Order (stack)

omit [DecidableEq L] in
theorem encoded (P : Operator L) (K : L → Operator I) :
    stack (encode P K)=((1:Operator I) ⊗ₖ P) * stack K := by
  ext ⟨a,b⟩ i : 1
  simp [stack,encode,Matrix.sum_apply,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,ite_mul]

theorem complete_encode (p : P ∈ unitary (Operator L)) (k : complete K) :
    complete (encode P K) := by
  change Order.gram (encode P K)=1
  rw [← Order.stack_gram,encoded,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
    (_ ⊗ₖ _)ᴴ,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    before p,Matrix.one_mul,one_kronecker_one,Matrix.one_mul,Coherence.isometry k]

omit [DecidableEq I] [DecidableEq L] [DecidableEq J] [Fintype L] in
theorem book_congr (C E : L → Operator J) (S : Operator J)
    (h : book K T R=book C E S) :
    cross K T R=cross C E S := by
  ext i j : 1
  exact mul_left_cancel₀ (by norm_num : (1/2:ℂ)≠0) (by rw [← join,h,join])

end ClockFlow.Interference
