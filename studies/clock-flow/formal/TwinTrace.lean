import ClockFlow.TwinSame

/-! Each display column is isometric on its input. Reading a final
joint effect therefore induces an effect on each labeled branch. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def restrictTo (P : Operator I) (T : Operator (I × (Bool × Bool))) (i : Bool) :=
  (stack (write P i))ᴴ*T*stack (write P i)

theorem restrict_nonneg (P : Operator I) (t : 0 ≤ T) (i : Bool) :
    0 ≤ restrictTo P T i :=
  nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp t).conjTranspose_mul_mul_same _)

theorem restrict_effect (p : IsStarProjection P) (t : effect T) (i : Bool) :
    effect (restrictTo P T i) := by
  have n := restrict_nonneg P (sub_nonneg.mpr t.2) i
  rw [restrictTo,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,stack_gram,
    show gram (write P i)=1 from full_write p i,sub_nonneg] at n
  exact ⟨restrict_nonneg P t.1 i,n⟩

theorem display_score (P : Operator I) (W : Bool → Operator I)
    (T : Operator (I × (Bool × Bool))) : dot (display P W) T=score W (restrictTo P T) := by
  rw [display,← Answer.dot_sum,score]
  apply sum_congr rfl
  intro i _
  rw [dot,dot,archive,restrictTo,Matrix.mul_assoc (_*W i),trace_mul_cycle,trace_mul_comm]

theorem approximate (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R)
    (z : channel U R=R) (t : effect T) :
    |dot (report P P U R) T-dot (staticPair P R) T| ≤ Real.sqrt (1-disagree P U R) := by
  rw [report_display p c,static_display p c,display_score,display_score,abs_sub_comm,
    ← chosen_error]
  exact exact_reader (common_valid r p c) (selected_valid r p c z) (choice_parent p.one_sub)
    (restrict_effect p t) (common_perfect r p c)

end ClockFlow.Twin
