import ClockFlow.SnapshotRange
import ClockFlow.BasisCoexist

/-! Implement a proposed link by exchanging two registers. The full
state and every measured observable can remain the same in the frozen account. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}
open Matrix GroundRelation Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable [DecidableEq I] {R : Operator (I × I)} {X Y : Operator I}

def turn (I : Type*) [DecidableEq I] : Operator (I × I) :=
  Cells.perm (Equiv.prodComm I I)

omit [Fintype I] in
theorem turn_adj (I : Type*) [DecidableEq I] : (turn I)ᴴ=turn I := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [turn,Cells.perm,eq_comm,and_comm]

theorem turn_unit (I : Type*) [Fintype I] [DecidableEq I] : turn I ∈ unitary (Operator (I × I)) :=
  unitary.mem_iff.mpr (Cells.perm_unitary _)

theorem turn_square (I : Type*) [Fintype I] [DecidableEq I] : turn I*turn I=1 := by
  simpa only [turn_adj] using before (turn_unit I)

theorem left_turn (R : Operator (I × I)) (x y : I × I) :
    (turn I * R) x y=R x.swap y := by
  rw [Matrix.mul_apply,sum_eq_single x.swap]
  · simp [turn,Cells.perm]
  · intro z _ n
    have h : z.swap≠x := by
      intro t
      exact n (by rw [← t,Prod.swap_swap])
    simp [turn,Cells.perm,h]
  simp

theorem right_turn (R : Operator (I × I)) (x y : I × I) :
    (R * turn I) x y=R x y.swap := by
  simp [Matrix.mul_apply,turn,Cells.perm,mul_ite]

theorem turn_channel (R : Operator (I × I)) (x y : I × I) :
    channel (turn I) R x y=R x.swap y.swap := by
  rw [channel,turn_adj,right_turn,left_turn]

theorem turn_tensor (X Y : Operator I) : turn I * (X ⊗ₖ Y) = (Y ⊗ₖ X) * turn I := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [left_turn,right_turn]
  simp [kroneckerMap_apply,mul_comm]

end ClockFlow.Snapshot
