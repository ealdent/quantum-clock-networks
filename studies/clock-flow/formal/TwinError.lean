import ClockFlow.TwinInput

/-! The static hypothesis answers both questions by reading one bit.
For the dynamic hypothesis its error against that reader is precisely
the probability that the recorded answers fail to disagree. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

theorem idle_channel (R : Operator I) : channel 1 R=R := by simp [channel]

def common (P R : Operator I) := selected (1-P) 1 R

theorem common_valid (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R) :
    source (common P R) R :=
  selected_valid r p.one_sub ((Commute.one_left _).sub_left c) (idle_channel _)

theorem common_perfect (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R) :
    error (common P R) (bit (1-P))=0 := by
  rw [perfect (common_valid r p c) (choice_parent p.one_sub)]
  intro i
  rw [common,selected,idle_channel,bit_action p.one_sub ((Commute.one_left _).sub_left c),
    ← Matrix.mul_assoc,show bit (1-P) i * bit (1-P) i=bit (1-P) i from
      (sharp_bit p.one_sub i).isIdempotentElem]

theorem chosen_error (P R U : Operator I) :
    error (selected P U R) (bit (1-P))=1-disagree P U R := by
  rw [error,score,Fintype.sum_bool,selected,selected,bit_yes,bit_yes,bit_no,bit_no,
    sub_sub_cancel,disagree]

end ClockFlow.Twin
