import ClockFlow.ShiftQuiet
import ClockFlow.RepeatSquared

/-! Two balanced two-level systems. A perfectly visible insertion, an
invisible attribution and a stationary reading of the discrepancy coexist. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

def level (i : Bool) : ℝ := if i then 1 else 0
def dual (i : Bool) := -level i
def H := charges (total level dual)
def input := ray (false,false)
def question := symmetric (true,true) (false,false)
def first := diagonal (left (J:=Bool) level Real.pi)
def second := diagonal (right (I:=Bool) dual (-Real.pi))

theorem constrained : H ()*input=0 := by
  rw [H,charges,input,ray,diag_single]
  simp [total,dual]

theorem linked_pair : same (total level dual) (true,true) (false,false) := by
  intro l
  simp [total,dual]

theorem first_allowed : allowed H first :=
  diag_allowed _ (u:=left level Real.pi) (fun _ => phase_length _ _)

theorem sure : disagree question first input=1 := by
  rw [question,first,input,half_gap]
  norm_num [left,phase,level,Complex.exp_pi_mul_I]

theorem untouched_input : channel first input=input :=
  ray_kept _ (u:=left level Real.pi) (fun _ => phase_length _ _)

theorem balanced : normalizedAny H input first second :=
  zero_mirror (ray_density _).1.nonneg (ray_here _ _) constrained _

theorem no_quiet_signal (P : Operator (Bool × Bool)) (p : IsStarProjection P)
    (h : ignored P input=input) : disagree P first input=0 :=
  basis_quiet p _ h

theorem one_static :
    ∃ F ∈ symmetries H, F ∈ Set.Icc 0 1 ∧ Commute F question ∧
      Answer.dot input F=1 ∧ ∀ R, 0 ≤ R → Answer.dot R F=disagree question first R := by
  obtain ⟨F,a,e,c,_,k⟩ := one_question (symmetric_here linked_pair)
    (symmetric_sharp _ _) first_allowed
  exact ⟨F,a,e,c,(k _ (ray_density _).1.nonneg).symm.trans sure,fun R r => (k _ r).symm⟩

end ClockFlow.Shifts
