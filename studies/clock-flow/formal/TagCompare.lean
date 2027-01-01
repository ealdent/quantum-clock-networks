import ClockFlow.TagMass

/-! A mismatch is an ordinary sum of two joint Born probabilities.
The matrix expression keeps the relative phase information of the input. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I] [DecidableEq J]

def gap (P : Operator I) (Q : Operator J) (M : Matrix I J ℂ) :=
  weight (P*M-M*Q)

omit [DecidableEq I] [DecidableEq J] in
theorem gap_zero : gap P Q M=0 ↔ P*M=M*Q := weight_zero.trans sub_eq_zero

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem separate (h : IsStarProjection P) (M N : Matrix I J ℂ) :
    (P*M)ᴴ*(N-P*N)=0 := by
  rw [conjTranspose_mul,show Pᴴ=P from h.isSelfAdjoint,Matrix.mul_assoc,Matrix.mul_sub,
    ← Matrix.mul_assoc P,show P*P=P from h.isIdempotentElem,sub_self,Matrix.mul_zero]

omit [DecidableEq J] in
theorem split_left (h : IsStarProjection P) (M : Matrix I J ℂ) :
    weight (P*M)+weight ((1-P)*M)=weight M := by
  rw [Matrix.sub_mul,Matrix.one_mul,← weight_ortho (separate h M M),add_sub_cancel]

omit [DecidableEq I] [DecidableEq J] in
theorem weight_adj (M : Matrix I J ℂ) : weight Mᴴ=weight M := by
  rw [weight,weight,conjTranspose_conjTranspose,trace_mul_comm]

omit [DecidableEq I] in
theorem split_right (h : IsStarProjection Q) (M : Matrix I J ℂ) :
    weight (M*Q)+weight (M*(1-Q))=weight M := by
  have g := split_left h Mᴴ
  rw [← weight_adj (Q*Mᴴ),← weight_adj ((1-Q)*Mᴴ),weight_adj M,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sub,conjTranspose_one,
    show Qᴴ=Q from h.isSelfAdjoint] at g
  exact g

theorem gap_probability (h : IsStarProjection P) (Q : Operator J) (M : Matrix I J ℂ) :
    gap P Q M=weight (P*M*(1-Q))+weight ((1-P)*M*Q) := by
  have k := separate h (M-M*Q) (M*Q)
  rw [Matrix.mul_sub P,← Matrix.mul_assoc P] at k
  rw [gap,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,
    ← weight_sub k]
  congr 1
  abel

theorem gap_le (h : IsStarProjection P) (q : IsStarProjection Q) (M : Matrix I J ℂ) :
    gap P Q M≤weight M := by
  rw [gap_probability h]
  linarith [split_left h M,split_right q (P*M),split_right q ((1-P)*M),
    weight_nonneg (P*M*Q),weight_nonneg ((1-P)*M*(1-Q))]

end ClockFlow.Tag
