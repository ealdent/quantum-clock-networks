import ClockFlow.CommandWitness
import ClockFlow.TwinClocks

/-! Summing every answer of the two-contact question leaves just the intervening unitary. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

open Shifts

theorem record_sum (A U : Operator I) : total (Twin.record A A U)=U := by
  have t : ∑ b, Repeat.bit A b=1 := by
    rw [Fintype.sum_bool,Repeat.bit_yes,Repeat.bit_no,add_sub_cancel]
  rw [total,Fintype.sum_prod_type]
  simp only [Twin.record,← Matrix.sum_mul,t,Matrix.one_mul]
  rw [← Matrix.mul_sum,t,Matrix.mul_one]

theorem proposed_sum (A U : Operator I) (b : Bool) :
    total (Twin.proposed A U b)=if b then U else 1 := record_sum _ _

theorem inserted (r : 0≤R) (A U : Operator I) :
    chance (Twin.proposed A U true) (Twin.proposed A U false) R=1/4*Repeat.click 1 U R := by
  rw [score r,proposed_sum,proposed_sum]
  norm_num

theorem balanced_overlap : trace (first*mixture)=0 := by
  have t : first*input=input := by
    rw [first,input,ray,diag_single]
    norm_num [left,Shifts.phase,level]
  have v : first*upper= -upper := by
    rw [first,upper,ray,diag_single]
    norm_num [left,Shifts.phase,level,Complex.exp_pi_mul_I]
  have s : trace input=1 := (ray_density _).2
  have k : trace upper=1 := (ray_density _).2
  rw [mixture,Matrix.mul_smul,Matrix.mul_add,t,v,trace_smul,trace_add,trace_neg,s,k,add_neg_cancel,
    smul_zero]

end ClockFlow.Commands
