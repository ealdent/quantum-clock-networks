import ClockFlow.PartitionSupports

/-! The unoccupied complement can be given to any chosen label.
It vanishes against the source and respects all the same symmetries. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def rest (C : L → Operator I) := 1-∑ i, C i

omit [DecidableEq I] [DecidableEq L] in
theorem Pieces.left (c : Pieces C) (i : L) : C i*(∑ j, C j)=C i := by
  rw [Matrix.mul_sum,sum_eq_single i]
  · exact (c.sharp i).isIdempotentElem
  · exact fun j _ n => c.orth i j n.symm
  simp

omit [DecidableEq I] [DecidableEq L] in
theorem Pieces.right (c : Pieces C) (i : L) : (∑ j, C j)*C i=C i := by
  rw [Matrix.sum_mul,sum_eq_single i]
  · exact (c.sharp i).isIdempotentElem
  · exact fun j _ n => c.orth j i n
  simp

omit [DecidableEq L] in
theorem Pieces.remainder (c : Pieces C) : IsStarProjection (rest C) := by
  apply IsStarProjection.one_sub
  constructor
  · change (∑ j, C j)*(∑ j, C j)=_
    rw [Matrix.sum_mul]
    exact sum_congr rfl fun i _ => c.left i
  change (∑ j, C j)ᴴ=_
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => (c.sharp i).isSelfAdjoint

omit [DecidableEq L] in
theorem Pieces.before (c : Pieces C) (i : L) : C i * rest C=0 := by
  rw [rest,Matrix.mul_sub,Matrix.mul_one,c.left,sub_self]

omit [DecidableEq L] in
theorem Pieces.after (c : Pieces C) (i : L) : rest C * C i=0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,c.right,sub_self]

omit [DecidableEq L] in
theorem rest_zero (a : ∀ i, C i*R=W i) (t : ∑ i, W i=R) : rest C*R=0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul]
  simp_rw [a,t,sub_self]

omit [DecidableEq L] in
theorem rest_stays (k : ∀ i, Commute A (C i)) : Commute A (rest C) := by
  apply (Commute.one_right A).sub_right
  rw [Commute,SemiconjBy,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (k i).eq

end ClockFlow.Partition
