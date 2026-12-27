import ClockFlow.CoherenceNearest

/-! Within its range the archive preserves products and the trace.
Two factorizations can be compared on the original system. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem lift_star (K : L → Operator I) (A : Operator I) : (archive K A)ᴴ=archive K Aᴴ := by
  simp only [archive,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq L] in
theorem lift_mul (k : Tag.complete K) (A B : Operator I) :
    archive K A*archive K B=archive K (A*B) := by
  simp only [archive,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stack K)ᴴ (stack K),isometry k,Matrix.one_mul]

omit [DecidableEq L] in
theorem lift_gram (k : Tag.complete K) (T : Operator I) :
    archive K T*(archive K T)ᴴ=archive K (T*Tᴴ) := by rw [lift_star,lift_mul k]

omit [DecidableEq L] in
theorem inner (k : Tag.complete K) (T B : Operator I) (S : Operator (I × L)) :
    Recall.pairing (archive K T) (S*archive K (B*T))=
      dot (T*Tᴴ) (((stack K)ᴴ*S*stack K)*B) := by
  rw [Recall.pairing,lift_star,archive,archive,dot,Matrix.mul_assoc (stack K*Tᴴ),
    trace_mul_cycle,trace_mul_comm (T*Tᴴ)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stack K)ᴴ (stack K),isometry k,Matrix.one_mul]

omit [DecidableEq I] in
theorem gram_weight (a : GroundRelation.density (A*Aᴴ)) : Tag.weight A=1 := by
  rw [Tag.weight,trace_mul_comm,a.2,Complex.one_re]

end ClockFlow.Coherence
