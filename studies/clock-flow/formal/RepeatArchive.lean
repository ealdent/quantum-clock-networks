import ClockFlow.RepeatPair

/-! With a fixed conserved family of branch matrices the proposed
protocol has a static realization with all quantum records retained. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

open Order
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ} {F : L → Expression I}

def recordedState (F : L → Expression I) (U R : Operator I) :=
  archive (fun b => F b U) R

omit [DecidableEq L] [Fintype L] in
theorem same_record (a : identical H R U V) (f : ∀ b, uses H n (F b)) :
    recordedState F U R=recordedState F V R := by
  ext ⟨i,b⟩ ⟨j,c⟩ : 1
  rw [recordedState,recordedState,archive_block,archive_block,a n _ _ (f b) (f c)]

theorem legal_record (u : allowed H U) (r : GroundRelation.density R)
    (w : R ∈ symmetries H) (h : ∀ i, (H i).IsHermitian)
    (f : ∀ b, uses H n (F b)) (t : complete (fun b => F b U)) :
    GroundRelation.density (recordedState F U R) ∧
    ∀ i, Commute (blockDiagonal (fun _ : L => H i)) (recordedState F U R) := by
  refine ⟨archive_density t r,fun i => archive_preserves h
    (fun j (_ : L) => h j) (fun j b => ?_) i (central_iff.mp w _ ⟨i,Or.inl rfl⟩).symm⟩
  exact (central_iff.mp ((f b).here (allowed_iff.mp u).2) _ ⟨j,Or.inl rfl⟩).symm.eq

def readout (F : L → Expression I) (U R : Operator I) (b : L) :=
  dot (recordedState F U R) (blockDiagonal (ready b 1))

theorem recorded_born (F : L → Expression I) (U R : Operator I) (b : L) :
    readout F U R b=(trace (channel (F b U) R)).re := by
  rw [readout,dot,recordedState,archived_test,Matrix.mul_one]

theorem observed (p : IsStarProjection P) (V U R : Operator I) :
    disagree P (Vᴴ*U) R =
    readout (pair P V) U R (true,false)+readout (pair P V) U R (false,true) := by
  rw [disagree,dot,dot,born_projection p.one_sub,born_projection p,recorded_born,
    recorded_born,← compose,← compose,← compose,← compose]
  simp only [pair,bit_yes,bit_no,Matrix.mul_assoc]

end ClockFlow.Repeat
