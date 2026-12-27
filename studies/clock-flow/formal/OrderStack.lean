import ClockFlow.OrderIntertwine

/-! A finite family of matrices as one map into a system with a
pointer. Resolving the pointer recovers every matrix, including its phase. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}

def stack (K : L → Operator I) : Matrix (I × L) I ℂ :=
  Matrix.of fun p j => K p.2 p.1 j

def takeRow (R : Matrix (I × L) I ℂ) (l : L) : Operator I :=
  Matrix.of fun i j => R (i,l) j

def gram (K : L → Operator I) := ∑ l, (K l)ᴴ*K l

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem stack_take (R : Matrix (I × L) I ℂ) : stack (takeRow R)=R := rfl

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem take_stack (K : L → Operator I) : takeRow (stack K)=K := rfl

omit [DecidableEq I] [DecidableEq L] in
theorem stack_gram (K : L → Operator I) : (stack K)ᴴ * stack K=gram K := by
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply,stack,of_apply,Fintype.sum_prod_type,
    gram,Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem stack_product (K : L → Operator I) (X : Operator I) :
    stack K * X=stack fun l => K l*X := by
  ext i j : 1
  simp only [Matrix.mul_apply,stack,of_apply]

omit [DecidableEq I] in
theorem blocks (T K : L → Operator I) :
    blockDiagonal T * stack K=stack fun l => T l * K l := by
  ext ⟨i,l⟩ j : 1
  simp [Matrix.mul_apply,blockDiagonal_apply,stack,Fintype.sum_prod_type,ite_mul]

omit [DecidableEq I] [DecidableEq L] in
theorem gram_pos (K : L → Operator I) : 0 ≤ gram K :=
  nonneg_iff_posSemidef.mpr ((stack_gram K) ▸ posSemidef_conjTranspose_mul_self (stack K))

end ClockFlow.Order
