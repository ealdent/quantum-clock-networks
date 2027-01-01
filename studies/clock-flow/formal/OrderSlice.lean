import ClockFlow.OrderArchive

/-! Read an arbitrary output question without disturbing the record
label. Pulling this question back to the system is a matrix identity. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

omit [DecidableEq I] [DecidableEq L] in
theorem stack_pair (K T : L → Operator I) :
    (stack K)ᴴ*stack T=∑ l, (K l)ᴴ*T l := by
  ext i j : 1
  simp only [Matrix.mul_apply,conjTranspose_apply,stack,of_apply,Fintype.sum_prod_type,
    Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq I] in
theorem slice (K T : L → Operator I) :
    (stack K)ᴴ*blockDiagonal T*stack K=∑ l, (K l)ᴴ*T l*K l := by
  rw [Matrix.mul_assoc,blocks,stack_pair]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem slice_one (K : L → Operator I) (l : L) (F : Operator I) :
    (stack K)ᴴ*blockDiagonal (ready l F)*stack K=(K l)ᴴ*F*K l := by
  rw [slice,sum_eq_single l]
  · simp [ready]
  · intro i _ n
    simp [ready,n]
  simp

omit [DecidableEq I] in
theorem archived_test (K : L → Operator I) (X : Operator I) (l : L) (F : Operator I) :
    trace (archive K X * blockDiagonal (ready l F))=trace (channel (K l) X * F) := by
  rw [archive,Matrix.mul_assoc (_*X),trace_mul_cycle,slice_one,channel,
    Matrix.mul_assoc (K l*X)]
  exact (trace_mul_cycle _ _ _).symm

omit [DecidableEq I] [DecidableEq J] in
theorem rectangular (M : Matrix J I ℂ) (Y : Operator J) (R : Operator I) :
    trace (state M * (Y ⊗ₖ Rᵀ))=trace (Mᴴ*Y*M*R) := by
  rw [state,trace_mul_cycle,trace_mul_comm,ket_product]
  simp only [Matrix.mul_assoc]
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,ket,
    conjTranspose_apply,of_apply,Fintype.sum_unique]
  rw [sum_comm]

end ClockFlow.Order
