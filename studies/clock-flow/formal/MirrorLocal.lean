import ClockFlow.PhaseControlled

/-! The two systems are coexistent. Compare a controlled operation on the resident side with one supported on the hidden side. -/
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

def here (J : Type*) [DecidableEq J] (A : Operator I) := A ⊗ₖ (1:Operator J)

omit [DecidableEq I] in
theorem left (A : Operator I) (S : Operator (I × J)) :
    forget (here J A*S)=A*forget S := by
  ext a b : 1
  simp [forget,here,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,ite_mul,mul_ite,mul_sum]
  rw [sum_comm]

omit [DecidableEq I] in
theorem right (A : Operator I) (S : Operator (I × J)) :
    forget (S*here J A)=forget S*A := by
  ext a b : 1
  simp [forget,here,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,mul_ite,sum_mul]
  rw [sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem adj (A : Operator I) (J : Type*) [DecidableEq J] :
    (here J A)ᴴ=here J Aᴴ := by rw [here,conjTranspose_kronecker,conjTranspose_one]; rfl

theorem separate (A : Operator I) (C : Operator J) :
    Commute (here J A) (remote I C) := by
  rw [Commute,SemiconjBy,here,remote,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq I] in
theorem local_mul (A B : Operator I) (J : Type*) [Fintype J] [DecidableEq J] :
    here J A*here J B=here J (A*B) := by
  rw [here,here,← mul_kronecker_mul,Matrix.one_mul]; rfl

omit [DecidableEq J] in
theorem remote_mul (I : Type*) [Fintype I] [DecidableEq I] (C E : Operator J) :
    remote I C*remote I E=remote I (C*E) := by
  rw [remote,remote,← mul_kronecker_mul,Matrix.one_mul]; rfl

end ClockFlow.MirrorOrder
