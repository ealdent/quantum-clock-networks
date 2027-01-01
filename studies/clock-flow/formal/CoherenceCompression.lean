import ClockFlow.CoherenceQuestion

/-! Reflect the retained system alone. Compression to the input range
scales the original reflection by one minus the mismatch effect. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

theorem signed (p : IsStarProjection P) (q : IsStarProjection Q) :
    diagonalPart P Q + P - 1=Answer.reflect P * (1-gapEffect P Q) := by
  rw [diagonalPart,Answer.reflect,two_smul,closed p q]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_assoc,show P*P=P from p.isIdempotentElem]
  rw [← Matrix.mul_assoc P P,show P*P=P from p.isIdempotentElem]
  abel

theorem compress_reflection {K : Slots → Operator I} (k : Tag.complete K) (P : Operator I) :
    (stack K)ᴴ*Answer.reflect (system P)*stack K=Answer.reflect (Tag.pull K P) := by
  rw [Answer.reflect,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul,isometry k,system,slice]
  rfl

theorem on_input (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    (stack (actual P U))ᴴ*Answer.reflect (system P)*stack (actual P U)=
      Answer.reflect P * (1-gapEffect P (other U P)) := by
  rw [compress_reflection (actual_ok p u),retained_both p,← signed p (other_sharp p u),
    Answer.reflect,smul_smul]
  norm_num

theorem squared (p : IsStarProjection P) (q : IsStarProjection Q) :
    (Answer.reflect P * (1-gapEffect P Q)) * (Answer.reflect P * (1-gapEffect P Q))=
      (1-gapEffect P Q)*(1-gapEffect P Q) := by
  have c := Answer.reflect_commutes.mpr
    ((Commute.one_right P).sub_right (closed_first p q).symm)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ _ (Answer.reflect P),← c.eq,
    ← Matrix.mul_assoc,(Answer.mirror p).sq,Matrix.one_mul]

end ClockFlow.Coherence
