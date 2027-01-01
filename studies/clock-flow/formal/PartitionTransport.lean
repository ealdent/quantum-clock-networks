import ClockFlow.PartitionEquivalence

/-! Move the unresolved unitary into the reference state. This makes
the criterion apply to arbitrary amplitudes with a unitary sum. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def align (K : L → Operator I) (U : Operator I) := fun l => K l * Uᴴ

omit [DecidableEq L] in
theorem align_total (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I)) :
    resolves (align K U) := by
  unfold resolves align
  rw [← Matrix.sum_mul,t,after u]

omit [DecidableEq L] in
theorem align_complete (a : Tag.complete K) (u : U ∈ unitary (Operator I)) :
    Tag.complete (align K U) := by
  change gram (align K U)=1
  unfold align
  rw [← stack_gram,← stack_product,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc U,Coherence.isometry a,Matrix.mul_one,after u]

omit [DecidableEq L] [Fintype L] in
theorem align_row (K : L → Operator I) (R : Operator I) (u : U ∈ unitary (Operator I)) (i : L) :
    align K U i*channel U R=K i*R*Uᴴ := by
  simp only [align,channel,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U,before u,Matrix.one_mul]

omit [DecidableEq L] [Fintype L] in
theorem align_block (K : L → Operator I) (R : Operator I)
    (u : U ∈ unitary (Operator I)) (i j : L) :
    align K U i * channel U R * (align K U j)ᴴ=K i*R*(K j)ᴴ := by
  rw [align_row K R u,align,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,before u,Matrix.mul_one]

omit [DecidableEq L] [Fintype L] in
theorem align_archive (K : L → Operator I) (R : Operator I)
    (u : U ∈ unitary (Operator I)) : archive (align K U) (channel U R)=archive K R := by
  ext ⟨i,l⟩ ⟨j,b⟩ : 1
  rw [archive_block,archive_block,align_block K R u]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem align_charge (x : A.IsHermitian) (k : ∀ i, Commute A (K i))
    (b : Commute A U) (i : L) : Commute A (align K U i) :=
  (k i).mul_right (Order.reverse x x b.eq).symm

end ClockFlow.Partition
