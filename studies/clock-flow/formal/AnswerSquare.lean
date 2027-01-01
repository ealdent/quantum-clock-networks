import ClockFlow.AnswerScore

/-! A square independent of both record bits. Opposite signs on
interchanging the two test directions cancel the cross terms. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def mix (U W : Operator I) (x y : ℝ) (a b : Bool) :=
  (x*sign a) • U + (y*sign b) • W

omit [Fintype I] [DecidableEq I] in
theorem mix_herm (u : U.IsHermitian) (w : W.IsHermitian) (x y : ℝ) (a b : Bool) :
    (mix U W x y a b).IsHermitian := by
  simp only [IsHermitian,mix,conjTranspose_add,conjTranspose_smul,star_trivial,u.eq,w.eq]

theorem mix_square (u : Symmetry U) (e : U*W= -(W*U)) (x y : ℝ) (a b : Bool) :
    mix U W x y a b * mix U W x y a b =
      x^2 • (1:Operator I)+y^2 • (W*W) := by
  have t (r : ℝ) (c : Bool) : (r*sign c)*(r*sign c)=r^2 := by
    rw [mul_mul_mul_comm,sign_sq,mul_one,sq]
  simp only [mix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,u.sq,t,e,smul_neg]
  rw [mul_comm (y*sign b) (x*sign a)]
  abel

omit [DecidableEq I] in
theorem dot_mix (R U W : Operator I) (x y : ℝ) (a b : Bool) :
    dot R (mix U W x y a b) =
      x*(sign a*dot R U) + y*(sign b*dot R W) := by
  simp only [dot,mix,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,mul_assoc]

theorem dot_square (r : 0 ≤ R) (h : X.IsHermitian) :
    0 ≤ dot R 1 - 2 * dot R X + dot R (X*X) := by
  have n := (Complex.nonneg_iff.mp
    ((nonneg_iff_posSemidef.mp r).conjTranspose_mul_mul_same (1-X)).trace_nonneg).1
  rw [conjTranspose_sub,conjTranspose_one,h.eq,trace_mul_cycle,trace_mul_comm] at n
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    trace_sub,Complex.sub_re] at n
  unfold dot
  rw [Matrix.mul_one]
  linarith

end ClockFlow.Answer
