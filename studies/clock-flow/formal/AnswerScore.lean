import ClockFlow.AnswerReflection

/-! Contrasts of the four probes. The specified questions attain
both individual maxima needed in the exact comparison. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

theorem Symmetry.reversed (u : Symmetry U) (e : U*W= -(W*U)) (X : Operator I) :
    dot W (U*X*U)= -dot W X := by
  rw [dot,dot,← Matrix.mul_assoc,trace_mul_cycle, e,Matrix.neg_mul,
    Matrix.mul_assoc W U,← Matrix.mul_assoc U,u.sq,Matrix.one_mul,
    trace_neg,Complex.neg_re]

theorem Symmetry.balanced (u : Symmetry U) (e : U*W= -(W*U)) : dot W 1=0 := by
  have m := u.reversed e 1
  rw [Matrix.mul_one,u.sq] at m
  linarith

theorem Symmetry.score (u : Symmetry U) : dot U U=Fintype.card I := by
  simp only [dot,u.sq,trace_one,Complex.natCast_re]

theorem Symmetry.contrast (u : Symmetry U) (f : F.IsHermitian) :
    dot (oddPart U F) (reflect F)=weight (oddPart U F) := by
  have w := u.odd_herm f
  have a := u.anti F
  rw [← dot_self w]
  calc
    _ = 2*dot (oddPart U F) F-dot (oddPart U F) 1 := by
      simp only [dot,reflect,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul]
    _ = dot (oddPart U F) (F-U*F*U) := by
      rw [dot_symm _ (F-_),dot_sub,dot_symm F,dot_symm (_*_*_),u.reversed a,u.balanced a]
      ring

theorem reference_score (P X : Operator I) :
    dot (reflect P) X=dot P X-dot (1-P) X := by
  simp only [dot,reflect,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul]
  ring

omit [DecidableEq I] in
theorem second_score (U F X : Operator I) :
    dot (oddPart U F) X=dot F X-dot (U*F*U) X := dot_sub _ _ _

end ClockFlow.Answer
