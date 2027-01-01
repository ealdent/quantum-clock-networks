import ClockFlow.OrderSlice

/-! The probability used in the order test is a simultaneous reading
of the stationary code. Summing over unseen labels counts every outcome. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

open Answer
omit [DecidableEq L] in
theorem code_trace (K : L → Operator I) (F : Operator (I × L)) (R : Operator I) :
    dot (state (stack K * bell I)) (F ⊗ₖ Rᵀ)=chance ((stack K)ᴴ*F*stack K) R := by
  rw [chance,dot,dot,rectangular,rectangular,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem branch_test (K : L → Operator I) (l : L) (R : Operator I) :
    dot (state (stack K * bell I)) (flag I l ⊗ₖ Rᵀ)=chance ((K l)ᴴ*K l) R := by
  have m : flag I l=blockDiagonal (ready l 1) := rfl
  rw [code_trace,m,slice_one,Matrix.mul_one]

omit [DecidableEq L] in
theorem chance_sum (K : L → Operator I) (R : Operator I) :
    ∑ l, chance ((K l)ᴴ*K l) R=chance (gram K) R := by
  simp only [chance,witness]
  simp only [gram,dot,trace_sum,Complex.re_sum,mul_sum]

theorem code_test (K : L → Operator I) (R : Operator I) :
    ∑ l, dot (state (stack K * bell I)) (flag I l ⊗ₖ Rᵀ)=chance (gram K) R := by
  simp_rw [branch_test]
  exact chance_sum _ _

end ClockFlow.Order
