import ClockFlow.SourceSignReader

/-! The two sign choices give orthogonal isometries on every input, including entangled inputs by linearity. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

open Order (stack gram)

omit [DecidableEq I] [DecidableEq L] in
theorem inner (K T : L → Operator I) :
    (stack K)ᴴ*stack T= ∑ i, (K i)ᴴ*T i := by
  ext a b : 1
  simp only [stack,of_apply,conjTranspose_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq L] in
theorem negative_sign (K T : L → Operator I) :
    (stack (superpose K T))ᴴ * stack (superpose (fun i => -K i) T)=
      (1/2:ℝ) • (-gram K+gram T) := by
  rw [inner]
  simp only [gram,Fintype.sum_prod_type,Fintype.sum_bool,superpose,Bool.false_eq_true,
    if_true,if_false,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm (Tag.factor Bool) (star _),Coherence.half_scalar,
    Matrix.mul_neg,smul_neg,sum_neg_distrib,smul_add,smul_sum]

theorem plus : answer true=superpose (reading true) (reading false) := by
  rw [sign_answer,show Interference.turn true=1 from rfl,Interference.as_is]

theorem minus : answer false=superpose (fun i => -reading true i) (reading false) := by
  rw [sign_answer,show Interference.turn false= -1 from rfl,Interference.reverse]

theorem apart : (stack (answer true))ᴴ * stack (answer false)=0 := by
  rw [plus,minus,negative_sign,show gram (reading true)=1 from (Interference.reading_ok true).complete,
    show gram (reading false)=1 from (Interference.reading_ok false).complete,neg_add_cancel,smul_zero]

theorem orthogonal {s t : Bool} (h : s≠t) : (stack (answer s))ᴴ * stack (answer t)=0 := by
  cases s <;> cases t
  · exact (h rfl).elim
  · simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose apart
  · exact apart
  exact (h rfl).elim

end ClockFlow.SourceSign
