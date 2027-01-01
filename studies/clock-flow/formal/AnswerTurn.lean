import ClockFlow.AnswerRegion

/-! A reversible command that takes the first question into an
anticommuting one. It conserves all charges shared by the two directions. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def turn (U W : Operator I) := (Real.sqrt 2)⁻¹ • (U+W)

theorem norm_two : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹=1/2 := by
  rw [← mul_inv,← sq,Real.sq_sqrt (by norm_num),one_div]

theorem turn_symm (u : Symmetry U) (w : Symmetry W) (e : U*W= -(W*U)) :
    Symmetry (turn U W) := by
  constructor
  · rw [turn,IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_add,
      u.herm.eq,w.herm.eq]
  rw [turn,Matrix.smul_mul,Matrix.mul_smul,smul_smul,norm_two,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,u.sq,w.sq,e]
  module

theorem turn_law (u : Symmetry U) (w : Symmetry W) :
    U * turn U W=turn U W * W := by
  rw [turn,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,u.sq,w.sq,add_comm]

theorem turn_conserves (u : Commute H U) (w : Commute H W) :
    Commute H (turn U W) := (u.add_right w).smul_right _

theorem turn_result (p : IsStarProjection P) (w : Symmetry W)
    (e : reflect P * W= -(W * reflect P)) :
    reflect (pull (singleOp (turn (reflect P) W)) P)=W := by
  have u := mirror p
  have r := turn_symm u w e
  have m := congrArg (fun T => turn (reflect P) W * T) (turn_law u w)
  dsimp only at m
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r.sq,Matrix.one_mul] at m
  simp only [pull,Fintype.sum_unique,singleOp,r.herm.eq]
  have t (S : Operator I) (s : S*S=1) : reflect (S*P*S)=S*reflect P*S := by
    rw [reflect,reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,s]
  rw [t _ r.sq,m]

end ClockFlow.Answer
