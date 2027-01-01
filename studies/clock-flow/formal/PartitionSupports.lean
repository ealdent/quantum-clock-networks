import ClockFlow.PartitionTrace

/-! The support projection of each positive row reads that row back
from the original source. Distinct supports are orthogonal. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def support (W : L → Operator I) (i : L) := fit (W i) (W i)

structure Pieces (C : L → Operator I) : Prop where
  sharp : ∀ i, IsStarProjection (C i)
  orth : ∀ i j, i≠j → C i*C j=0

omit [Fintype L] [DecidableEq L] in
theorem supported (g : ∀ i, 0 ≤ W i) (h : ∀ i j, i≠j → W i*W j=0)
    (i j : L) (n : i≠j) : support W i * W j=0 := by
  rw [support,fit,Matrix.mul_assoc,(nonneg_iff_posSemidef.mp (g i)).isHermitian.eq,
    h i j n,Matrix.mul_zero]

omit [Fintype L] [DecidableEq L] in
theorem support_pieces (g : ∀ i, 0 ≤ W i) (h : ∀ i j, i≠j → W i*W j=0) :
    Pieces (support W) := by
  refine ⟨fun i => fit_projection (W i),?_⟩
  intro i j n
  change support W i * (W j * reciprocal ((W j)ᴴ*W j) * (W j)ᴴ)=0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,supported g h i j n,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq L] in
theorem support_reads (t : ∑ i, W i=R) (g : ∀ i, 0 ≤ W i) (h : ∀ i j, i≠j → W i*W j=0)
    (i : L) : support W i * R=W i := by
  rw [← t,Matrix.mul_sum,sum_eq_single i]
  · exact fit_sends rfl
  · exact fun j _ n => supported g h i j n.symm
  simp

omit [Fintype L] [DecidableEq L] in
theorem support_stays (a : A.IsHermitian) (k : ∀ i, Commute A (W i)) (i : L) :
    Commute A (support W i) :=
  (fit_central a a (k i).eq (k i).eq).symm

end ClockFlow.Partition
