import ClockFlow.CoherenceBlend

/-! The original equal mixture and a spectator cell realize the whole
lower boundary. Both source components are invariant under the insertion. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

open Shifts

def spectator := ray (false,true)

theorem spectator_fixed : question*spectator=spectator := by
  have g : Conserving.swap (true,true) (false,false)*spectator=spectator := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 1
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [Conserving.swap,spectator,ray,mul_single_apply_same,Equiv.swap_apply_def]
  rw [question,symmetric,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,g]
  module

theorem spectator_quiet : Commute question spectator := by
  have p : IsStarProjection question := symmetric_sharp _ _
  have q : GroundRelation.density spectator := ray_density _
  have h := congrArg Matrix.conjTranspose spectator_fixed
  rw [conjTranspose_mul,q.1.isHermitian.eq,show questionᴴ=question from p.isSelfAdjoint] at h
  exact spectator_fixed.trans h.symm

theorem spectator_still : Commute first spectator :=
  (fixed first_allowed.1).mp
    (ray_kept _ (u:=left level Real.pi) (fun _ => phase_length _ _))

theorem spectator_zero : disagree question first spectator=0 := by
  apply (no_mismatch (symmetric_sharp _ _) (ray_density _).1.nonneg).mpr
  change first*question*spectator=question*first*spectator
  rw [Matrix.mul_assoc,Matrix.mul_assoc,spectator_fixed,spectator_still.eq,
    ← Matrix.mul_assoc,spectator_fixed]

theorem low (m : ℝ) (s : 0≤m) (t : m≤1) :
    let R := blend m mixture spectator
    GroundRelation.density R ∧ Commute question R ∧ channel first R=R ∧
    disagree question first R=m ∧
    ∃ Y, GroundRelation.density Y ∧ Commute (system question) Y ∧
      ∀ T, effect T → |dot (archive (actual question first) R) T-dot Y T|≤m/2 := by
  have p : IsStarProjection question := symmetric_sharp _ _
  have u := first_allowed.1
  have a := archive_density (actual_ok p u) mix_density
  have b : GroundRelation.density spectator := ray_density _
  have j := Answer.mirror (system_sharp p)
  refine ⟨blend_ok s t mix_density b,blend_comm ((undisturbed p).mp mix_quiet) spectator_quiet m,
    (fixed u).mpr (blend_comm ((fixed u).mp mix_steady) spectator_still m),
    blend_gap p u s t mix_density b mix_sure spectator_zero,
    _,blend_ok s t (erase_density j a) (archive_density (actual_ok p u) b),
    blend_comm (Answer.reflect_commutes.mp (erases j _)) (quiet p b spectator_quiet spectator_zero) m,?_⟩
  intro T e
  rw [blend_lift]
  exact blend_limit j s a _ e

end ClockFlow.Coherence
