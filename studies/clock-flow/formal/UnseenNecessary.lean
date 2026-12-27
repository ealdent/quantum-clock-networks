import ClockFlow.UnseenBlocks

/-! Every hidden sharp explanation has a diagonal reduced notebook.
Every one that preserves the source also kills every visible cross block. -/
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

omit [DecidableEq L] in
theorem necessary (c : Sharp C) (e : matchesAll C S X) : scalarQuiet X := by
  intro i j n
  rw [← e,trace_forget,trace_mul_cycle,show (C j)ᴴ=C j from (c.sharp j).isSelfAdjoint,
    c.orth j i n.symm,Matrix.zero_mul,trace_zero]

omit [DecidableEq L] in
theorem must_vanish (c : Sharp C) (t : quiet C S) (e : matchesAll C S X) : noCross X := by
  intro i j n
  rw [← e,Partition.sharp_diagonal c t i j n]
  ext a b : 1
  simp [forget]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem implies_scalarQuiet (g : noCross X) : scalarQuiet X := by
  intro i j n
  rw [g i j n,trace_zero]

omit [DecidableEq L] in
theorem trace_input (c : Sharp C) (e : matchesAll C S X) : trace S=trace X := by
  rw [← trace_blocks X]
  have z (i : L) : trace (block X i i)=trace (C i*S) := by
    rw [← e,trace_forget,trace_mul_cycle,show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint,
      show C i*C i=C i from (c.sharp i).isIdempotentElem]
  simp_rw [z]
  rw [← trace_sum,← Matrix.sum_mul,show ∑ i, C i=1 from c.full,Matrix.one_mul]

omit [DecidableEq L] in
theorem fixed_visible (c : Sharp C) (e : matchesAll C S X) :
    forget S=∑ i, ∑ j, block X i j := by
  have t := Partition.sum_archive c.full S
  rw [show channel 1 S=S by simp [channel]] at t
  unfold matchesAll at e
  simp_rw [← e]
  conv_lhs => rw [← t]
  ext a b : 1
  simp only [forget,of_apply,Matrix.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end ClockFlow.Unseen
