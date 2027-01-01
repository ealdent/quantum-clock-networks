import ClockFlow.AnswerExample

/-! Factor the two compared effects into the same reference test and
the two system questions. The intervening command may be nonunitary. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}
variable {J : Type*} [Fintype J] [DecidableEq J] {Q : Operator J} {K : L → Operator I}

omit [DecidableEq I] [Fintype I] [Fintype J] [DecidableEq J] in
theorem sum_joint (G : L → Operator I) (Q : Operator J) :
    (∑ l, (G l) ⊗ₖ Q)=(∑ l, G l) ⊗ₖ Q := by
  ext i j : 1
  simp only [Matrix.sum_apply,kroneckerMap_apply,sum_mul]

omit [DecidableEq I] in
theorem pull_joint (P : Operator I) (Q : Operator J) (K : L → Operator I) :
    pull (lift J K) (P ⊗ₖ Q)=(pull K P) ⊗ₖ Q := by
  simp only [pull,lift,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,sum_joint]

omit [DecidableEq I] in
theorem pull_add (K : L → Operator I) (X Y : Operator I) :
    pull K (X+Y)=pull K X+pull K Y := by
  simp only [pull,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]

theorem direct_eq (k : complete K) (P : Operator I) (Q : Operator J) :
    direct P Q K=opposite (pull K P) Q := by
  rw [direct,opposite,pull_add,pull_joint,pull_joint,pull_complement k,opposite]

omit [DecidableEq I] in
theorem contrast_pair (q : IsStarProjection Q) (X Y A B : Operator I) :
    (X ⊗ₖ (1-Q)ᵀ + Y ⊗ₖ Qᵀ) * (A ⊗ₖ (1-Q)ᵀ + B ⊗ₖ Qᵀ) =
    (X*A) ⊗ₖ (1-Q)ᵀ + (Y*B) ⊗ₖ Qᵀ := by
  have h := transpose_projection q
  rw [transpose_sub,transpose_one,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    h.one_sub_mul_self,h.mul_one_sub_self,kronecker_zero,kronecker_zero,zero_add,
    add_zero,show (1-Qᵀ)*(1-Qᵀ)=1-Qᵀ from h.one_sub.isIdempotentElem,
    show Qᵀ*Qᵀ=Qᵀ from h.isIdempotentElem]

end ClockFlow.Answer
