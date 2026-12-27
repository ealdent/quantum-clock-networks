import ClockFlow.CoherenceSetup

/-! Pull the retained system question through both arms of the experiment.
The last recording leaves this particular question unchanged. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def diagonalPart (P Q : Operator I) := P*Q*P+(1-P)*Q*(1-P)

theorem arm (p : IsStarProjection P) (U A : Operator I) :
    ∑ b, (bit P b*U*A)ᴴ*P*(bit P b*U*A)=Aᴴ*other U P*A := by
  have h (B : Operator I) :
      (B*U*A)ᴴ*P*(B*U*A)=Aᴴ*Uᴴ*(Bᴴ*P*B)*U*A := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [Fintype.sum_bool,h,h,bit_yes,bit_no,show Pᴴ=P from p.isSelfAdjoint,
    show (1-P)ᴴ=1-P from p.one_sub.isSelfAdjoint,p.one_sub_mul_self,
    show P*P=P from p.isIdempotentElem,show P*P=P from p.isIdempotentElem]
  simp [other,Matrix.mul_assoc]

theorem retained (p : IsStarProjection P) (U : Operator I) :
    Tag.pull (Twin.record P P U) P=diagonalPart P (other U P) := by
  rw [Tag.pull,Fintype.sum_prod_type]
  simp only [Twin.record,arm p,Fintype.sum_bool,bit_yes,bit_no,
    show Pᴴ=P from p.isSelfAdjoint,show (1-P)ᴴ=1-P from p.one_sub.isSelfAdjoint,diagonalPart]

theorem retained_idle (p : IsStarProjection P) : Tag.pull (Twin.record P P 1) P=P := by
  rw [retained p,other,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    diagonalPart,p.one_sub_mul_self,show P*P=P from p.isIdempotentElem,
    show P*P=P from p.isIdempotentElem,Matrix.zero_mul,add_zero]

theorem retained_both (p : IsStarProjection P) (U : Operator I) :
    Tag.pull (actual P U) P=(1/2:ℝ) • (diagonalPart P (other U P) + P) := by
  rw [actual,combined,weighted]
  change (1/2:ℝ) • (Tag.pull (Twin.record P P U) P+Tag.pull (Twin.record P P 1) P)=_
  rw [retained_idle p,retained p]

end ClockFlow.Coherence
