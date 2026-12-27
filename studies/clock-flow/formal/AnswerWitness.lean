import ClockFlow.AnswerJoint

/-! All test scores can be obtained on one fixed state. The
reference asks the transposed question in the correlated basis. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

omit [DecidableEq I] in
theorem overlap (M N : Operator I) : trace ((ket M)ᴴ*ket N)=trace (Mᴴ*N) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,ket,
    conjTranspose_apply,of_apply,Fintype.sum_unique]
  rw [sum_comm]

omit [DecidableEq I] in
theorem reference_trace (M X Y : Operator I) :
    trace (state M*(X ⊗ₖ Yᵀ))=trace (Mᴴ*(X*M*Y)) := by
  rw [state,trace_mul_cycle,trace_mul_comm,ket_product,overlap]

theorem witness (X Y : Operator I) :
    dot (state (bell I)) (X ⊗ₖ Yᵀ)=(Fintype.card I:ℝ)⁻¹ * dot Y X := by
  have q := Complex.normSq_eq_conj_mul_self (z:=factor I)
  rw [factor_square,starRingEnd_apply] at q
  rw [dot_symm Y X,dot,dot,reference_trace,bell,conjTranspose_smul,conjTranspose_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    smul_smul,← q,trace_smul,smul_eq_mul]
  simp

omit [DecidableEq I] in
theorem transpose_pos (p : 0 ≤ X) : 0 ≤ Xᵀ :=
  nonneg_iff_posSemidef.mpr (nonneg_iff_posSemidef.mp p).transpose

omit [DecidableEq I] in
theorem dot_scale (X Y : Operator I) (x : ℝ) :
    dot (x • X) Y=x*dot X Y := by
  rw [dot,dot,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]

end ClockFlow.Answer
