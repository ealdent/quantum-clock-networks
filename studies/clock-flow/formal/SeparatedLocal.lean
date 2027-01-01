import ClockFlow.SeparatedSource

/-! The first record is entirely on the hidden factor. Even with an
arbitrary joint source, tracing that factor kills every block between
different first answers. -/
noncomputable section
namespace ClockFlow.Separated
open Matrix Finset Conserving
open Order (archive archive_block archive_density)
open Tag (ket state balance zero_sector complete)
open Partition (Sharp quiet)
open Unseen (matchesAll common)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R U A B : Operator I} {S : Operator (I × J)}
  {P : L → Operator I} {Q : D → Operator I} {C : L → Operator J}
  {M : Matrix I J ℂ}

def remote (I : Type*) [DecidableEq I] (B : Operator J) := (1:Operator I) ⊗ₖ B

omit [DecidableEq J] in
theorem slide (B : Operator J) (S : Operator (I × J)) :
    Unseen.forget (remote I B*S)=Unseen.forget (S*remote I B) := by
  ext i j : 1
  simp [Unseen.forget,remote,Matrix.mul_apply,kroneckerMap_apply,Matrix.one_apply,
    Fintype.sum_prod_type,ite_mul,mul_ite]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _

omit [DecidableEq D] [Fintype D] [DecidableEq L] in
theorem remote_keeps (c : Sharp C) (Q : D → Operator I) (a : L) (b : D) :
    remote I (C a)ᵀ * localPair C Q (a,b)=localPair C Q (a,b) := by
  change ((1:Operator I) ⊗ₖ (C a)ᵀ)*(Q b ⊗ₖ (C a)ᵀ)=_
  rw [← mul_kronecker_mul,Matrix.one_mul,← Matrix.transpose_mul,
    show C a*C a=C a from (c.sharp a).isIdempotentElem]
  rfl

omit [DecidableEq D] [Fintype D] [DecidableEq L] in
theorem remote_kills (c : Sharp C) (Q : D → Operator I) {a g : L} (n : a≠g) (d : D) :
    (localPair C Q (g,d))ᴴ * remote I (C a)ᵀ=0 := by
  change (Q d ⊗ₖ (C g)ᵀ)ᴴ*((1:Operator I) ⊗ₖ (C a)ᵀ)=0
  rw [conjTranspose_kronecker,show ((C g)ᵀ)ᴴ=(C g)ᵀ from
    (Tag.transpose_projection (c.sharp g)).isSelfAdjoint,← mul_kronecker_mul,
    ← Matrix.transpose_mul,c.orth a g n,transpose_zero,kronecker_zero]

omit [DecidableEq D] [Fintype D] [DecidableEq L] in
theorem local_zero (c : Sharp C) (Q : D → Operator I) (S : Operator (I × J))
    {a g : L} (n : a≠g) (b d : D) :
    Unseen.forget (localPair C Q (a,b)*S*(localPair C Q (g,d))ᴴ)=0 := by
  rw [← remote_keeps c Q a b,Matrix.mul_assoc,Matrix.mul_assoc,slide,
    Matrix.mul_assoc,Matrix.mul_assoc S,remote_kills c Q n,Matrix.mul_zero,Matrix.mul_zero]
  ext i j : 1
  simp [Unseen.forget]

end ClockFlow.Separated
