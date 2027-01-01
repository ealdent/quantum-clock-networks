import ClockFlow.OrderProbe

/-! The real Hilbert-Schmidt pairing. No assumption about how a label
was produced enters this calculation. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

def pairing (X Y : Operator I) := (trace (Xᴴ*Y)).re

omit [DecidableEq I] in
theorem symmetric (X Y : Operator I) : pairing X Y=pairing Y X := by
  have m := congrArg Complex.re (trace_conjTranspose (Xᴴ*Y))
  simpa only [pairing,conjTranspose_mul,conjTranspose_conjTranspose,starRingEnd_apply,
    Complex.conj_re] using m.symm

omit [DecidableEq I] in
theorem scaled (X Y : Operator I) (t : ℝ) : pairing X (t • Y)=t*pairing X Y := by
  simp only [pairing,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq I] in
theorem difference (X Y M : Operator I) :
    pairing X (Y-M)=pairing X Y-pairing X M := by
  simp only [pairing,Matrix.mul_sub,trace_sub,Complex.sub_re]

omit [DecidableEq I] in
theorem together (X Y M : Operator I) :
    pairing X (Y+M)=pairing X Y+pairing X M := by
  simp only [pairing,Matrix.mul_add,trace_add,Complex.add_re]

omit [DecidableEq I] in
theorem diagonal_pair (X : Operator I) : pairing X X=weight X := rfl

omit [DecidableEq I] in
theorem move (a : A.IsHermitian) (M N : Operator I) :
    pairing (A*M) N=pairing M (A*N) := by
  simp only [pairing,conjTranspose_mul,a.eq,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem evaluate (M A : Operator I) :
    dot (M*Mᴴ) A=pairing M (A*M) := by
  rw [dot,pairing,trace_mul_comm,← Matrix.mul_assoc,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

end ClockFlow.Recall
