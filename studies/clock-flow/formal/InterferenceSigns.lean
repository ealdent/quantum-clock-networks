import ClockFlow.InterferenceRandom

/-! Both terms of the mixture are legitimate fixed sharp accounts with a unitary answer encoding. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Shifts

theorem sharp_read (p : IsStarProjection A) (s : Bool) :
    Sharp (Twin.decoded A s) := by
  refine ⟨Twin.decoded_sharp p s,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    cases s <;> simp only [Twin.decoded,Bool.false_eq_true,if_true,if_false,Twin.once,Twin.sameBit] <;>
      split <;> split <;> first | exact Matrix.zero_mul _ | exact Matrix.mul_zero _ |
        apply Twin.mutually_exclusive p; intro m; subst d; cases a <;> cases b <;> cases c <;> simp_all
  rw [Partition.resolves,Fintype.sum_prod_type]
  cases s <;> simp [Twin.decoded,Twin.once,Twin.sameBit,bit]

omit [Fintype I] [DecidableEq I] in
theorem as_is (K : L → Operator I) : encode 1 K=K := by
  funext i
  simp [encode,Matrix.one_apply,ite_smul]

omit [Fintype I] [DecidableEq I] in
theorem reverse (K : L → Operator I) : encode (-1) K=fun i => -K i := by
  funext i
  simp [encode,Matrix.one_apply,ite_smul]

theorem negative (L : Type*) [Fintype L] [DecidableEq L] :
    (-1:Operator L) ∈ unitary (Operator L) := by
  constructor <;> simp

def reading (s : Bool) := Twin.decoded question s

theorem reading_ok (s : Bool) : Sharp (reading s) := sharp_read (symmetric_sharp _ _) s

theorem matched (s : Bool) : cross (proposed s) (proposed s) mixture=cross (reading s) (reading s) mixture := by
  ext a b : 1
  exact congrArg trace (Partition.blocks_of_equal (Twin.mixed_sector s) a b)

end ClockFlow.Interference
