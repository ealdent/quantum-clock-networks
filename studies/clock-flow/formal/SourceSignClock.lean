import ClockFlow.SourceSignAgreement

/-! Reading one energy-dependent sign suffices to match the whole coherent two-clock experiment. -/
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

abbrev Cell := Bool × Bool

def seed (b : Bool) : Operator Cell := if b then input else upper

def sign (b : Bool) : ℂ := if b then 1 else -1

theorem seed_ok (b : Bool) : GroundRelation.density (seed b) := by
  cases b <;> exact ray_density _

theorem stationary (b : Bool) : H ()*seed b=0 := by
  cases b
  · exact upper_constraint
  exact constrained

theorem flipped (b : Bool) : Repeat.disagree question first (seed b)=1 := by
  cases b
  · exact upper_sure
  exact sure

theorem phase (b : Bool) : first*seed b=sign b • seed b := by
  cases b
  · change first*upper= (-1:ℂ) • upper
    rw [first,upper,ray,diag_single]
    norm_num [left,Shifts.phase,level,Complex.exp_pi_mul_I]
  change first*input= (1:ℂ) • input
  rw [first,input,ray,diag_single]
  norm_num [left,Shifts.phase,level]

def answer (b : Bool) := signed question (sign b)

def fixed := archive (actual question first) mixture

theorem same (b : Bool) :
    archive (actual question first) (seed b)=archive (answer b) (seed b) :=
  match_component (seed_ok b) (symmetric_sharp _ _) first_allowed.1 (flipped b) (phase b)

theorem initial : mixture=blend (1/2) (seed true) (seed false) := by
  rw [mixture,blend,smul_add,show (1:ℝ)-1/2=1/2 by norm_num]
  rfl

theorem reconstruction :
    fixed=blend (1/2) (archive (answer true) (seed true))
      (archive (answer false) (seed false)) := by
  rw [fixed,initial,Coherence.blend_lift,same,same]

end ClockFlow.SourceSign
