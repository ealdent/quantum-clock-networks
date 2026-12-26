import ClockFlow.SnapshotState

/-! Two successive contacts at one site, separated by exchange,
have exactly the same Born effects as contacts with two coexisting sites. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
open Matrix GroundRelation Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable [DecidableEq I] {R : Operator (I × I)} {X Y : Operator I}

def here (X : Operator I) : Operator (I × I) := X ⊗ₖ (1:Operator I)

def twice (X Y : Operator I) := here Y * turn I * here X

theorem contact (X Y : Operator I) : twice X Y=turn I*(X ⊗ₖ Y) := by
  rw [twice,here,here,← turn_tensor,Matrix.mul_assoc,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]

theorem overlap (A B C D : Operator I) :
    (twice A B)ᴴ * twice C D=(Aᴴ*C) ⊗ₖ (Bᴴ*D) := by
  rw [contact,contact,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (turn I)ᴴ,
    before (turn_unit I),Matrix.one_mul,conjTranspose_kronecker,mul_kronecker_mul]

theorem records (X Y : Operator I) (R : Operator (I × I)) :
    trace (channel (twice X Y) R)=trace (R*((Xᴴ*X) ⊗ₖ (Yᴴ*Y))) := by
  rw [channel,trace_mul_cycle,overlap,trace_mul_comm]

theorem coherent {J : Type*} [Fintype J] (X Y : J → Operator I) (z : J → ℂ) :
    ∑ j, z j • twice (X j) (Y j) = turn I * ∑ j, z j • (X j ⊗ₖ Y j) := by
  rw [Matrix.mul_sum]
  exact sum_congr rfl fun j _ => by rw [contact,Matrix.mul_smul]

theorem all_cross_terms {J : Type*} [Fintype J] (X Y : J → Operator I) (z : J → ℂ) :
    let A := ∑ j, z j • twice (X j) (Y j)
    let B := ∑ j, z j • (X j ⊗ₖ Y j)
    Aᴴ*A=Bᴴ*B := by
  dsimp only
  rw [coherent,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (turn I)ᴴ,
    before (turn_unit I),Matrix.one_mul]

end ClockFlow.Snapshot
