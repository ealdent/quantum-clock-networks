import ClockFlow.CoherenceControl

/-! Keep the coherent command and both binary answers. Each arm alone
agrees with the corresponding classically selected experiment. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

abbrev Slots := Bool × Bool × Bool

def combined (M : Bool → Bool × Bool → Operator I) := superpose (M true) (M false)
def actual (P U : Operator I) := combined (Twin.proposed P U)
def copy (P : Operator I) := combined (Twin.decoded P)
def system (P : Operator I) := blockDiagonal (fun _ : Slots => P)

theorem record_ok (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    Tag.complete (Twin.record P P U) := by
  let Z := fun _ : Unit => (0:Operator I)
  have a : allowed Z U := ⟨u,fun _ => Commute.zero_right _⟩
  simpa only [pair,conjTranspose_one,Matrix.one_mul] using pair_complete p (idle Z) a

theorem actual_ok (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    Tag.complete (actual P U) :=
  normalized (record_ok p u) (record_ok p (unitary _).one_mem)

theorem copy_ok (p : IsStarProjection P) : Tag.complete (copy P) := by
  apply normalized (Twin.complete_once p)
  change Tag.complete (Twin.sameBit P)
  rw [← Twin.no_insert p]
  exact record_ok p (unitary _).one_mem

omit [DecidableEq I] in
theorem system_sharp (p : IsStarProjection P) : IsStarProjection (system P) := by
  constructor
  · change system P * system P=system P
    rw [system,← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext fun _ => p.isIdempotentElem)
  change (system P)ᴴ=system P
  rw [system,blockDiagonal_conjTranspose]
  exact congrArg blockDiagonal (funext fun _ => p.isSelfAdjoint)

theorem actual_here (a : P ∈ symmetries H) (u : allowed H U) :
    ∀ i, actual P U i ∈ symmetries H := by
  apply superpose_here
  · exact fun i => here_mul (here_mul (bit_here a i.2) (allowed_iff.mp u).2) (bit_here a i.1)
  exact fun i => here_mul (here_mul (bit_here a i.2) (here_one H)) (bit_here a i.1)

end ClockFlow.Coherence
