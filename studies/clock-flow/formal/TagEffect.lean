import ClockFlow.TagDecision

/-! The two ways to disagree give orthogonal sharp events. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I] [DecidableEq J]
open scoped MatrixOrder

def opposite (P : Operator I) (Q : Operator J) :=
  P ⊗ₖ (1-Q)ᵀ + (1-P) ⊗ₖ Qᵀ

omit [DecidableEq I] [DecidableEq J] in
theorem joint (p : IsStarProjection P) (q : IsStarProjection Q) :
    IsStarProjection (P ⊗ₖ Q) := by
  constructor
  · change (P ⊗ₖ Q)*(P ⊗ₖ Q)=_
    rw [← mul_kronecker_mul,show P*P=P from p.isIdempotentElem,
      show Q*Q=Q from q.isIdempotentElem]
  change (P ⊗ₖ Q)ᴴ=_
  rw [conjTranspose_kronecker,show Pᴴ=P from p.isSelfAdjoint,show Qᴴ=Q from q.isSelfAdjoint]

theorem sharp (p : IsStarProjection P) (q : IsStarProjection Q) :
    IsStarProjection (opposite P Q) := by
  apply (joint p (transpose_projection q.one_sub)).add (joint p.one_sub (transpose_projection q))
  rw [← mul_kronecker_mul,p.mul_one_sub_self,zero_kronecker]

theorem conserved (p : Commute A P) (q : Commute G Q) :
    Commute (balance A G) (opposite P Q) :=
  (preserve_charge p ((Commute.one_right G).sub_right q)).add_right
    (preserve_charge ((Commute.one_right A).sub_right p) q)

omit [DecidableEq I] [DecidableEq J] in
theorem born_projection (p : IsStarProjection P) (X : Operator I) :
    (trace (X*P)).re=(trace (channel P X)).re := by
  rw [channel,show Pᴴ=P from p.isSelfAdjoint,trace_mul_cycle,
    show P*P=P from p.isIdempotentElem,trace_mul_comm]

theorem born_gap (p : IsStarProjection P) (q : IsStarProjection Q) (M : Matrix I J ℂ) :
    (trace (state M * opposite P Q)).re=gap P Q M := by
  rw [opposite,Matrix.mul_add,trace_add,Complex.add_re,
    born_projection (joint p (transpose_projection q.one_sub)),
    born_projection (joint p.one_sub (transpose_projection q)),
    product_born,product_born,gap_probability p]

end ClockFlow.Tag
