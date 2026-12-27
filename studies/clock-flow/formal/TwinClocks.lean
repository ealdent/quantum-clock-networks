import ClockFlow.TwinOccupied

/-! The pure and the mixed half-period examples have an identical
static account for the entire final system and both record registers. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

open Shifts

theorem either (r : GroundRelation.density R) (p : IsStarProjection P)
    (u : U ∈ unitary (Operator I)) (s : channel U R=R) (m : disagree P U R=1)
    (b : Bool) : archive (proposed P U b) R=archive (decoded P b) R := by
  cases b
  · exact congrArg (fun F => archive F R) (no_insert p)
  exact (unchanged r p u s).mpr m

theorem single_sector (b : Bool) :
    archive (proposed question first b) input=archive (decoded question b) input :=
  either (ray_density _) (symmetric_sharp _ _) first_allowed.1 untouched_input sure b

theorem mixed_sector (b : Bool) :
    archive (proposed question first b) mixture=archive (decoded question b) mixture :=
  either mix_density (symmetric_sharp _ _) first_allowed.1 mix_steady mix_sure b

theorem fits_both (v : Bool) (i : Bool × Bool) :
    decoded question v i ∈ symmetries Shifts.H ∧
    IsStarProjection (decoded question v i) ∧ Commute question (decoded question v i) := by
  have b := symmetric_here linked_pair
  refine ⟨?_,decoded_sharp (symmetric_sharp _ _) v i,decoded_commutes _ _ _⟩
  cases v
  · change sameBit question i ∈ symmetries Shifts.H
    rw [sameBit]
    split
    · exact bit_here b _
    exact (symmetries _).zero_mem
  exact setting b _

end ClockFlow.Twin
