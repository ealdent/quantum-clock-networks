import ClockFlow.RepeatDecide
import ClockFlow.OrderSlice

/-! A resolved pair of binary records. Both complementary outcomes are
kept at each contact. Each branch is a polynomial of degree one. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def bit (P : Operator I) (b : Bool) := if b then P else 1-P

omit [Fintype I] in
theorem bit_yes (P : Operator I) : bit P true=P := rfl
omit [Fintype I] in
theorem bit_no (P : Operator I) : bit P false=1-P := rfl

theorem bit_complete (p : IsStarProjection P) : complete (bit P) := by
  rw [complete,Fintype.sum_bool,bit_yes,bit_no,show Pᴴ=P from p.isSelfAdjoint,
    show (1-P)ᴴ=1-P from p.one_sub.isSelfAdjoint,show P*P=P from p.isIdempotentElem,
    show (1-P)*(1-P)=1-P from p.one_sub.isIdempotentElem,add_sub_cancel]

theorem bit_here (p : P ∈ symmetries H) (i : Bool) : bit P i ∈ symmetries H := by
  cases i with
  | true => exact p
  | false => exact (symmetries H).sub_mem (here_one H) p

def pair (P V : Operator I) (b : Bool × Bool) : Expression I :=
  fun X => bit P b.2 * (Vᴴ*X) * bit P b.1

theorem once (p : P ∈ symmetries H) (v : allowed H V) (b : Bool × Bool) :
    uses H 1 (pair P V b) :=
  ((uses.box.product (allowed_iff.mp v.adj).2).product (bit_here p b.2)).together
    (uses.part (bit_here p b.1))

theorem close_bit (p : IsStarProjection P) (A : Operator I) :
    ∑ i, (bit P i*A)ᴴ*(bit P i*A)=Aᴴ*A := by
  simp_rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ _ (bit P _)]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,
    show ∑ i, (bit P i)ᴴ*bit P i=1 from bit_complete p,Matrix.mul_one]

theorem pair_complete (p : IsStarProjection P) (v : allowed H V) (u : allowed H U) :
    complete (fun b => pair P V b U) := by
  rw [complete,Fintype.sum_prod_type]
  simp only [pair,Matrix.mul_assoc]
  apply Eq.trans _ (bit_complete p)
  apply sum_congr rfl
  intro i _
  simp_rw [← Matrix.mul_assoc Vᴴ U,close_bit p]
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (Vᴴ*U)ᴴ,
    before (v.adj.mul u).1,Matrix.mul_one]

end ClockFlow.Repeat
