import ClockFlow.ShiftSteady
import ClockFlow.CompareBinary

/-! One sharp measurement with the answer kept, followed by any
unitary leaving the unread source unchanged. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def selected (Q U R : Operator I) (a : Bool) := channel U (channel (bit Q a) R)

theorem sharp_bit (q : IsStarProjection Q) (a : Bool) : IsStarProjection (bit Q a) := by
  cases a
  · exact q.one_sub
  exact q

theorem quiet_bit (k : Commute Q R) (a : Bool) : Commute (bit Q a) R := by
  cases a
  · exact (Commute.one_left _).sub_left k
  exact k

theorem mutually_exclusive (q : IsStarProjection Q) {a b : Bool} (n : a≠b) :
    bit Q a*bit Q b=0 := by
  cases a <;> cases b
  · exact (n rfl).elim
  · exact q.one_sub_mul_self
  · exact q.mul_one_sub_self
  exact (n rfl).elim

theorem bit_action (q : IsStarProjection Q) (k : Commute Q R) (a : Bool) :
    channel (bit Q a) R=bit Q a*R := by
  have y := sharp_bit q a
  rw [channel,show (bit Q a)ᴴ=bit Q a from y.isSelfAdjoint,Matrix.mul_assoc,
    ← (quiet_bit k a).eq,← Matrix.mul_assoc,show bit Q a*bit Q a=bit Q a from y.isIdempotentElem]

theorem choice_parent (q : IsStarProjection Q) : parent (bit Q) := by
  refine ⟨fun a => (sharp_bit q a).nonneg,?_⟩
  rw [Fintype.sum_bool,bit_yes,bit_no,add_sub_cancel]

theorem selected_valid (r : GroundRelation.density R) (q : IsStarProjection Q)
    (k : Commute Q R) (a : channel U R=R) : source (selected Q U R) R := by
  refine ⟨fun i => nonneg_iff_posSemidef.mpr
    ((r.1.mul_mul_conjTranspose_same (bit Q i)).mul_mul_conjTranspose_same U),?_,
    by rw [mass,r.2,Complex.one_re]⟩
  rw [Fintype.sum_bool,selected,selected,bit_action q k,bit_action q k,bit_yes,bit_no]
  unfold channel
  rw [← Matrix.add_mul,← Matrix.mul_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  exact a

end ClockFlow.Twin
