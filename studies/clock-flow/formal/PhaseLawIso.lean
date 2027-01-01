import ClockFlow.SourceSignBalance

/-! View a controlled unitary and a controlled scalar through the same two complete readouts. -/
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

def through (K T : L → Operator I) (U : Operator I) :=
  superpose (fun i => K i*U) T

def scalar (K T : L → Operator I) (z : ℂ) :=
  superpose (fun i => z • K i) T

def reject (K T : L → Operator I) (U : Operator I) :=
  rangeTest (through K T (-U))

omit [DecidableEq L] [Fintype L] in
theorem scalar_as (K T : L → Operator I) (z : ℂ) : scalar K T z=through K T (z • 1) := by
  simp only [through,scalar,Matrix.mul_smul,Matrix.mul_one]

omit [DecidableEq L] in
theorem complete_through (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I)) :
    complete (through K T U) := by
  apply Coherence.normalized _ t
  change Order.gram (fun i => K i*U)=1
  rw [← Order.stack_gram,← Order.stack_product,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (stack K)ᴴ,Coherence.isometry k,Matrix.mul_one,before u]

omit [DecidableEq L] in
theorem sharp (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I)) :
    IsStarProjection (reject K T U) := by
  have n : -U ∈ unitary (Operator I) := by
    constructor <;> simp [u.1,u.2]
  exact Coherence.range_sharp (complete_through k t n)

theorem legal (K T : L → Operator I) (U : Operator I) (a : A.IsHermitian)
    (k : ∀ i, Commute A (K i)) (t : ∀ i, Commute A (T i)) (u : Commute A U) :
    Commute (blockDiagonal (fun _ : Bool × L => A)) (reject K T U) := by
  apply Coherence.range_commutes a
  intro i
  unfold through superpose
  split
  · exact ((k _).mul_right u.neg_right).smul_right _
  exact (t _).smul_right _

end ClockFlow.PhaseLaw
