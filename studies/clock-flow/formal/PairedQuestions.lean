import ClockFlow.PairedInvariance

/-! A pair of resident records comprises two remaining systems and
two neutral labels. Define both questions without using the source or
the proposed transition. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

abbrev Pair (I L : Type*) := (I × L) × (I × L)

def systems (x : Pair I L) : Pair I L := ((x.2.1,x.1.2),(x.1.1,x.2.2))
def whole (x : Pair I L) : Pair I L := (x.2,x.1)
def different (x : Pair I L) := x.1.2 ≠ x.2.2
instance instDifferent : DecidablePred (different (I:=I) (L:=L)) :=
  fun x => inferInstanceAs (Decidable (x.1.2 ≠ x.2.2))

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
theorem sys_twice : Function.Involutive (systems (I:=I) (L:=L)) := fun _ => rfl

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
theorem all_twice : Function.Involutive (whole (I:=I) (L:=L)) := fun _ => rfl

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
theorem sys_diff (x : Pair I L) : different (systems x) ↔ different x := Iff.rfl

omit [DecidableEq I] [DecidableEq L] [Fintype I] [Fintype L] in
theorem all_diff (x : Pair I L) : different (whole x) ↔ different x := ne_comm

def memory (I L : Type*) [DecidableEq I] [DecidableEq L] : Operator (Pair I L) :=
  Coherence.fromSign (gate systems different)

def phase (I L : Type*) [DecidableEq I] [DecidableEq L] : Operator (Pair I L) :=
  Coherence.fromSign (gate whole different)

def joint (I L : Type*) [DecidableEq I] [DecidableEq L] :=
  (1/2:ℝ) • (memory I L+phase I L)

theorem memory_ok : effect (memory I L) :=
  Coherence.usable (gate_herm sys_twice sys_diff) (gate_cubic sys_twice sys_diff)

theorem phase_ok : effect (phase I L) :=
  Coherence.usable (gate_herm all_twice all_diff) (gate_cubic all_twice all_diff)

theorem joint_ok : effect (joint I L) := half_sum memory_ok phase_ok

theorem together : Commute (memory I L) (phase I L) := by
  have h : Commute (gate systems different : Operator (Pair I L)) (gate whole different) := by
    ext i j : 1
    rw [left,left]
    simp only [gate,of_apply,sys_diff,all_diff,show whole (systems i)=systems (whole i) from rfl]
  exact sign_stays (sign_stays h.symm).symm

end ClockFlow.Paired
