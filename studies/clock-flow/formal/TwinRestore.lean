import ClockFlow.TwinTrace

/-! The two original labeled blocks are recoverable from the display.
No difference is lost through the common second isometry. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

theorem write_column (p : IsStarProjection P) (a b : Bool) :
    (stack (write P a))ᴴ*stack (write P b) = if a=b then 1 else 0 := by
  by_cases k : a=b
  · subst b
    rw [if_pos rfl,stack_gram]
    exact full_write p a
  rw [if_neg k,stack_pair]
  apply sum_eq_zero
  rintro ⟨i,j⟩ _
  by_cases e : i=a
  · subst i
    rw [write_off k,Matrix.mul_zero]
  rw [write_off e,conjTranspose_zero,Matrix.zero_mul]

theorem restore (p : IsStarProjection P) (W : Bool → Operator I) (i : Bool) :
    restrictTo P (display P W) i=W i := by
  rw [restrictTo,display,Matrix.mul_sum,Matrix.sum_mul,sum_eq_single i]
  · rw [archive,← Matrix.mul_assoc,← Matrix.mul_assoc,write_column p,if_pos rfl,
      Matrix.one_mul,Matrix.mul_assoc,write_column p,if_pos rfl,Matrix.mul_one]
  · intro j _ k
    rw [archive,← Matrix.mul_assoc,← Matrix.mul_assoc,write_column p,if_neg (Ne.symm k)]
    simp
  simp

theorem exact (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R)
    (z : channel U R=R) : report P P U R=staticPair P R ↔ disagree P U R=1 := by
  refine ⟨fun h => ?_,equal_full r p c z⟩
  rw [report_display p c,static_display p c] at h
  have m : selected P U R=common P R := by
    funext i
    rw [← restore p (selected P U R) i,h,restore p]
  rw [← sub_eq_zero,← neg_sub,neg_eq_zero,← chosen_error,m,common_perfect r p c]

end ClockFlow.Twin
