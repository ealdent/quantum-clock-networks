import ClockFlow.UnseenExample

/-! Two ordinary sharp questions on distinct coexisting registers.
Each local question is independent of the other choice of basis. -/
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

def localPair (C : L → Operator J) (Q : D → Operator I) (v : L × D) :=
  Q v.2 ⊗ₖ (C v.1)ᵀ

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq D] [Fintype I] [Fintype J] in
theorem pair_sum (C : L → Operator J) (Q : D → Operator I) :
    ∑ i, localPair C Q i=(∑ i, Q i) ⊗ₖ (∑ j, C j)ᵀ := by
  rw [Fintype.sum_prod_type]
  ext a b : 1
  simp only [localPair,Matrix.sum_apply,kroneckerMap_apply,transpose_apply,mul_sum,sum_mul]

omit [DecidableEq L] [DecidableEq D] in
theorem local_sharp (c : Sharp C) (q : Sharp Q) : Sharp (localPair C Q) := by
  refine ⟨fun i => Tag.joint (q.sharp _) (Tag.transpose_projection (c.sharp _)),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨a,b⟩ n
    change (Q j ⊗ₖ (C i)ᵀ)*(Q b ⊗ₖ (C a)ᵀ)=0
    rw [← mul_kronecker_mul,← Matrix.transpose_mul]
    by_cases h : i=a
    · rw [q.orth j b (fun z => n (by rw [h,z])),zero_kronecker]
    rw [c.orth a i (Ne.symm h),transpose_zero,kronecker_zero]
  rw [Partition.resolves,pair_sum,show ∑ i, Q i=1 from q.full,show ∑ i, C i=1 from c.full,
    transpose_one,one_kronecker_one]

def chain (P : L → Operator I) (U : Operator I) (Q : D → Operator I) (v : L × D) :=
  Q v.2*U*P v.1

omit [DecidableEq L] [DecidableEq D] in
theorem sum_chain (p : Sharp P) (q : Sharp Q) (U : Operator I) :
    ∑ i, chain P U Q i=U := by
  rw [Fintype.sum_prod_type]
  simp only [chain,← Matrix.sum_mul,show ∑ i, Q i=1 from q.full,Matrix.one_mul]
  rw [← Matrix.mul_sum,show ∑ i, P i=1 from p.full,Matrix.mul_one]

omit [DecidableEq L] [DecidableEq D] in
theorem chain_ok (p : Sharp P) (u : U ∈ unitary (Operator I)) (q : Sharp Q) :
    complete (chain P U Q) := by
  rw [complete,Fintype.sum_prod_type]
  have t (i : L) : ∑ j, (Q j*U*P i)ᴴ*(Q j*U*P i)=(P i)ᴴ*P i := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (Q _)ᴴ (Q _)]
    rw [← Matrix.mul_sum,← Matrix.mul_sum,← Matrix.sum_mul,
      show ∑ i, (Q i)ᴴ*Q i=1 from q.complete,Matrix.one_mul,← Matrix.mul_assoc Uᴴ U,
      before u,Matrix.one_mul]
  simp only [chain,t]
  exact p.complete

end ClockFlow.Separated
