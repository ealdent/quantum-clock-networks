import ClockFlow.PhaseFamily

/-! Two individually invisible replacements of a relative operation require incompatible classical labels. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

open Shifts
abbrev Pair := Bool × Bool

def swapLevels := Conserving.swap (true,true) (false,false)
def commands (b : Bool) := if b then first else swapLevels

theorem allowed (b : Bool) : Conserving.allowed H (commands b) := by
  cases b
  · exact ⟨swap_unit _ _,fun i => central_iff.mp (swap_here linked_pair) _ ⟨i,Or.inl rfl⟩⟩
  exact first_allowed

theorem steady (b : Bool) : Commute (commands b) Shifts.mixture := by
  cases b
  · exact preserves_mix.smul_right (1/2:ℝ)
  have a := congrArg (· * first) mix_steady
  dsimp only [channel] at a
  rw [Matrix.mul_assoc _ firstᴴ,before first_allowed.1,Matrix.mul_one] at a
  exact a

theorem incompatible :
    first*swapLevels*Shifts.mixture≠swapLevels*first*Shifts.mixture := by
  intro h
  have z : Shifts.mixture*input=(1/2:ℝ) • input := by
    simp [Shifts.mixture,upper,input,ray,Matrix.add_mul]
  have t : first*input=input := by
    simpa [SourceSign.seed,SourceSign.sign] using SourceSign.phase true
  have w : swapLevels*input=single (true,true) (false,false) 1 := exchange_ray _ _
  have v := congrArg (· * input) h
  dsimp only at v
  rw [Matrix.mul_assoc _ Shifts.mixture,Matrix.mul_assoc _ Shifts.mixture,z,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.mul_assoc,t,w,first,diag_single] at v
  have y := congrFun (congrFun v (true,true)) (false,false)
  norm_num [left,Shifts.phase,Shifts.level,Complex.exp_pi_mul_I,Complex.real_smul] at y

theorem separate (s : Bool) : compatible (fun _ : Unit => commands s) Shifts.mixture :=
  ⟨fun _ => steady s,fun _ _ => rfl⟩

omit [DecidableEq L] in
theorem cannot {B C : Bool → L → Operator Pair} (b : ∀ i, complete (B i))
    (c : ∀ i, complete (C i)) : ¬model commands Shifts.mixture B C := by
  intro m
  exact incompatible ((necessary (fun i => (allowed i).1) b c m).2 true false)

end ClockFlow.PhaseLaw
