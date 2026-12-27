import ClockFlow.CoherenceCeiling

/-! A half-period on the balanced pair. The full quantum records agree
for each classical command. A conserving joint test separates the controlled
record from every state diagonal in the retained question. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

open Shifts

theorem half_period :
    (∀ s, archive (Twin.proposed question first s) mixture=
      archive (Twin.decoded question s) mixture) ∧
    dot (archive (actual question first) mixture) (witness question first)=1 ∧
    dot (archive (copy question) mixture) (witness question first)=1/2 :=
  contrast (symmetric_sharp _ _) first_allowed.1 mix_density
    ((undisturbed (symmetric_sharp _ _)).mp mix_quiet) mix_sure mix_steady

theorem balanced_charge : (Shifts.H ()).IsHermitian := by
  rw [Shifts.H,charges,IsHermitian,diagonal_conjTranspose]
  congr 1
  funext i
  simp [total]

theorem internal :
    let Y := archive (actual question first) mixture
    let T := witness question first
    let Q := system (Shifts.H ())
    GroundRelation.density Y ∧ Q*Y=0 ∧ effect T ∧ Commute Q T ∧
      ∀ X, GroundRelation.density X → Commute (system question) X → dot X T=1/2 := by
  have p : IsStarProjection question := symmetric_sharp _ _
  have f : question ∈ symmetries Shifts.H := symmetric_here linked_pair
  refine ⟨archive_density (actual_ok p first_allowed.1) mix_density,
    stays_zero f first_allowed () mix_constraint,valid p first_allowed.1,?_,
    fun _ x c => null_value p x c first⟩
  exact (stationary (fun _ => balanced_charge) f first_allowed ()
    (central_iff.mp mix_here _ ⟨(),Or.inl rfl⟩).symm).2

end ClockFlow.Coherence
