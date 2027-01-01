import ClockFlow.PartitionRest

/-! Add the remaining projection to a chosen label. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def fill (C : L → Operator I) (p i : L) := C i + if i=p then rest C else 0

theorem Pieces.fill_sharp (c : Pieces C) (p : L) : Sharp (fill C p) := by
  constructor
  · intro i
    by_cases h : i=p
    · rw [fill,if_pos h]
      constructor
      · change (C i+rest C)*(C i+rest C)=_
        rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,c.before,c.after,
          show C i*C i=C i from (c.sharp i).isIdempotentElem,
          show rest C*rest C=rest C from c.remainder.isIdempotentElem,zero_add,add_zero]
      change (C i+rest C)ᴴ=_
      rw [conjTranspose_add,show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint,
        show (rest C)ᴴ=rest C from c.remainder.isSelfAdjoint]
    simpa only [fill,if_neg h,add_zero] using c.sharp i
  · intro i j n
    by_cases a : i=p
    · have b : j≠p := n.symm.trans_eq a
      rw [fill,fill,if_pos a,if_neg b,add_zero,Matrix.add_mul,c.orth i j n,c.after,add_zero]
    by_cases b : j=p
    · rw [fill,fill,if_neg a,if_pos b,add_zero,Matrix.mul_add,c.orth i j n,c.before,add_zero]
    rw [fill,fill,if_neg a,if_neg b,add_zero,add_zero,c.orth i j n]
  · rw [resolves]
    simp only [fill,sum_add_distrib,sum_ite_eq',mem_univ,if_true,rest,add_sub_cancel]

theorem fill_reads (a : ∀ i, C i*R=W i) (t : ∑ i, W i=R) (p i : L) :
    fill C p i*R=W i := by
  rw [fill,Matrix.add_mul,a,ite_mul,rest_zero a t,Matrix.zero_mul,ite_self,add_zero]

theorem fill_stays (k : ∀ i, Commute A (C i)) (p i : L) : Commute A (fill C p i) := by
  apply (k i).add_right
  split
  · exact rest_stays k
  exact Commute.zero_right _

end ClockFlow.Partition
