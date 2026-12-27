import ClockFlow.RepeatBorn

/-! The same mismatch statistic has a second interpretation even on
the original space. Its effect is a squared difference of two projections.
It commutes with both, whether or not they commute with each other. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def gapEffect (P Q : Operator I) := (P-Q)*(P-Q)

omit [DecidableEq I] in
theorem closed (p : IsStarProjection P) (q : IsStarProjection Q) :
    gapEffect P Q=P+Q-P*Q-Q*P := by
  unfold gapEffect
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,show P*P=P from p.isIdempotentElem,
    show Q*Q=Q from q.isIdempotentElem]
  abel

omit [DecidableEq I] in
theorem closed_symm (P Q : Operator I) : gapEffect P Q=gapEffect Q P := by
  unfold gapEffect
  noncomm_ring

theorem closed_here (a : P ∈ symmetries H) (b : Q ∈ symmetries H) :
    gapEffect P Q ∈ symmetries H :=
  here_mul ((symmetries H).sub_mem a b) ((symmetries H).sub_mem a b)

omit [DecidableEq I] in
theorem closed_first (p : IsStarProjection P) (q : IsStarProjection Q) :
    Commute (gapEffect P Q) P := by
  rw [Commute,SemiconjBy,closed p q]
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_assoc,show P*P=P from p.isIdempotentElem]
  rw [← Matrix.mul_assoc P P,show P*P=P from p.isIdempotentElem]
  abel

omit [DecidableEq I] in
theorem closed_second (p : IsStarProjection P) (q : IsStarProjection Q) :
    Commute (gapEffect P Q) Q := by rw [closed_symm]; exact closed_first q p

omit [DecidableEq I] in
theorem closed_pos (p : IsStarProjection P) (q : IsStarProjection Q) :
    0 ≤ gapEffect P Q := by
  have h := (posSemidef_conjTranspose_mul_self (P-Q)).nonneg
  rwa [conjTranspose_sub,show Pᴴ=P from p.isSelfAdjoint,show Qᴴ=Q from q.isSelfAdjoint] at h

theorem closed_le (p : IsStarProjection P) (q : IsStarProjection Q) :
    gapEffect P Q ≤ 1 := by
  have h := closed_pos p q.one_sub
  rw [closed p q.one_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul] at h
  rw [← sub_nonneg,closed p q]
  convert h using 1
  abel

end ClockFlow.Repeat
