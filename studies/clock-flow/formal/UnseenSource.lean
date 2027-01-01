import ClockFlow.UnseenVectors

/-! One pure state and one sharp measurement suffice. Complete the
projections on the unused subspace with any chosen label. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

def device (M : L → Matrix I J ℂ) (p : L) := fill (atom M) p
def source (M : L → Matrix I J ℂ) := state (∑ i, M i)

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem picks (m : factors M X) (q : scalarQuiet X) (i : L) :
    atom M i*ket (∑ j, M j)=ket (M i) := by
  rw [ket_sum,Matrix.mul_sum,sum_eq_single i]
  · exact fit_sends rfl
  · exact fun j _ n => acts m q i j n.symm
  simp

omit [DecidableEq L] in
theorem none_left (m : factors M X) (q : scalarQuiet X) :
    Partition.rest (atom M)*ket (∑ i, M i)=0 := by
  rw [Partition.rest,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul]
  simp_rw [picks m q]
  rw [ket_sum,sub_self]

theorem selects (m : factors M X) (q : scalarQuiet X) (p i : L) :
    device M p i*ket (∑ j, M j)=ket (M i) := by
  rw [device,fill,Matrix.add_mul,picks m q]
  split
  · rw [none_left m q,add_zero]
  rw [Matrix.zero_mul,add_zero]

theorem output (m : factors M X) (q : scalarQuiet X) (p : L) :
    matchesAll (device M p) (source M) X := by
  intro i j
  rw [source,state,← Matrix.mul_assoc,selects m q p i,Matrix.mul_assoc,
    ← conjTranspose_mul,selects m q p j,reduce_pair,m]

theorem realized (m : factors M X) (q : scalarQuiet X) (x : GroundRelation.density X) (p : L) :
    Sharp (device M p) ∧ GroundRelation.density (source M) ∧ matchesAll (device M p) (source M) X := by
  have c := (pieces m q).fill_sharp p
  have e := output m q p
  exact ⟨c,⟨posSemidef_self_mul_conjTranspose _,(trace_input c e).trans x.2⟩,e⟩

end ClockFlow.Unseen
