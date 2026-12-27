import ClockFlow.InterferenceCopies

/-! No joint measurement on any finite number of independently encoded notebooks separates these two accounts. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

abbrev Page := Bool × Answers

def copies (n : ℕ) := joint n (fun _ => target)

def resample (n : ℕ) := ((1/2:ℂ)^n) • ∑ s : Fin n → Bool, joint n (fun i => candidate (s i))

theorem identical (n : ℕ) : copies n=resample n := by
  rw [copies,average,fresh]
  rfl

theorem branch_ok (n : ℕ) (s : Fin n → Bool) :
    GroundRelation.density (joint n (fun i => candidate (s i))) :=
  joint_ok (fun _ => candidate_ok _)

theorem resample_ok (n : ℕ) : GroundRelation.density (resample n) := by
  rw [← identical]
  exact joint_ok (fun _ => valid)

theorem indistinguishable (n : ℕ) (F : Operator (Fin n → Page)) :
    Answer.dot (copies n) F=Answer.dot (resample n) F := by rw [identical]

end ClockFlow.Interference
