import ClockFlow.BypassPair

/-! A dark-port click separates all remaining alternatives when a
coherent choice of the use count is an allowed resource. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def click (V U R : Operator I) := (trace (channel (arms V false U) R)).re

omit [DecidableEq I] in
theorem click_mass (V U M : Operator I) :
    click V U (M*Mᴴ)=weight (arms V false U*M) := by
  rw [click,weight,trace_mul_comm,conjTranspose_mul,channel]
  simp only [Matrix.mul_assoc]

theorem dark_when_equal (r : 0 ≤ R) :
    click V U R=0 ↔ U*R=V*R := by
  conv_lhs => rw [← root_gram r,click_mass]
  rw [weight_zero,gram_kernel,root_gram r,dark,Matrix.smul_mul,smul_eq_zero,
    or_iff_right (by norm_num),Matrix.sub_mul,sub_eq_zero]

theorem dark_chance (r : 0 ≤ R) (V U : Operator I) :
    0 ≤ click V U R := by
  rw [← root_gram r,click_mass]
  exact weight_nonneg _

theorem both_tests (u : allowed H U) (v : allowed H V) (r : 0 ≤ R) (w : R ∈ symmetries H) :
    ¬allCounts H R U V ↔ possibleSignal H R U V ∨ 0 < click V U R := by
  rw [any_grade u v r w,special_test v r,← dark_when_equal r,not_and_or]
  exact or_congr Iff.rfl (ne_comm.trans (lt_iff_le_and_ne.trans
    (and_iff_right (dark_chance r V U))).symm)

end ClockFlow.Repeat
