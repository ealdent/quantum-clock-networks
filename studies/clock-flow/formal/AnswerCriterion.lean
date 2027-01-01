import ClockFlow.AnswerDirect

/-! An arbitrary fixed comparison register cancels from the exact
commutation test. A perfect flip and a basis change behave differently. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}
variable {J : Type*} [Fintype J] [DecidableEq J] {Q : Operator J} {K : L → Operator I}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem tensor_sub (X Y : Operator I) (Q : Operator J) :
    (X ⊗ₖ Q)-(Y ⊗ₖ Q)=(X-Y) ⊗ₖ Q := by
  ext i j : 1
  simp only [sub_apply,kroneckerMap_apply,sub_mul]

theorem commutator_pair (q : IsStarProjection Q) (P F : Operator I) :
    opposite P Q * opposite F Q - opposite F Q * opposite P Q =
    (P*F-F*P) ⊗ₖ (1:Operator J) := by
  have d : (1-P)*(1-F)-(1-F)*(1-P)=P*F-F*P := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [opposite,opposite,contrast_pair q,contrast_pair q,add_sub_add_comm,
    tensor_sub,tensor_sub,d,← kronecker_add,← transpose_add,sub_add_cancel,transpose_one]

theorem comparison_record [Nonempty I] [Nonempty J] (p : IsStarProjection P)
    (q : IsStarProjection Q) (k : complete K) :
    answers (opposite P Q) (direct P Q K) ↔ Commute P (pull K P) := by
  rw [four (sharp p q) (direct_effect p q k),direct_eq k,Commute,SemiconjBy,← sub_eq_zero,
    commutator_pair q,Commute,SemiconjBy,← sub_eq_zero (a:=P*pull K P)]
  constructor
  · intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    ext r s : 1
    have m := congrArg (fun T : Operator (I × J) => T (r,j) (s,j)) h
    simpa only [kroneckerMap_apply,one_apply_eq,mul_one,zero_apply] using m
  intro h
  rw [h,zero_kronecker]

theorem flip_record (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    [Nonempty J] (q : IsStarProjection Q) :
    answers (opposite (bit I) Q) (direct (bit I) Q (singleOp (flip I))) := by
  have k := single_complete (flip_unit I)
  rw [comparison_record (bit_sharp I) q k]
  have t : pull (singleOp (flip I)) (bit I)=1-bit I := by
    have e := pull_complement k (bit I)
    simp only [pull,Fintype.sum_unique,singleOp,Matrix.mul_assoc,anti,
      ← Matrix.mul_assoc (flip I)ᴴ (flip I),before (flip_unit I),Matrix.one_mul] at e
    simp only [pull,Fintype.sum_unique,singleOp,Matrix.mul_assoc]
    conv_rhs => rw [e,sub_sub_cancel]
  rw [t]
  exact (Commute.one_right _).sub_right (Commute.refl _)

end ClockFlow.Answer
