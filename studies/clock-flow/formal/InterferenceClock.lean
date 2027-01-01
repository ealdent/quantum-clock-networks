import ClockFlow.InterferenceScore

/-! The two-clock threshold holds for every finite source and separate unitary encodings of the two answers. -/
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

open Shifts
abbrev Answers := Bool × Bool

def proposed (s : Bool) := Twin.proposed question first s
def target := book (proposed true) (proposed false) mixture

theorem proposed_ok (s : Bool) : complete (proposed s) := by
  cases s
  · exact Coherence.record_ok (symmetric_sharp _ _) (unitary _).one_mem
  exact Coherence.record_ok (symmetric_sharp _ _) first_allowed.1

theorem valid : GroundRelation.density target :=
  book_ok (proposed_ok true) (proposed_ok false) mix_density

theorem target_rate : rate target=1/2 := by
  rw [target,observed (proposed_ok _) (proposed_ok _) mix_density,proposed,proposed,mixed,
    Tag.weight_zero.mpr rfl,zero_div,add_zero]

theorem floor_clock {P Q : Operator Answers} {C E : Answers → Operator J}
    (p : P ∈ unitary (Operator Answers)) (q : Q ∈ unitary (Operator Answers))
    (c : Sharp C) (e : Sharp E) (r : GroundRelation.density S) :
    rate target + 1/64 ≤ rate (book (encode P C) (encode Q E) S) := by
  rw [target_rate]
  convert minimum p q c e r using 1
  norm_num

theorem impossible {P Q : Operator Answers} {C E : Answers → Operator J}
    (p : P ∈ unitary (Operator Answers)) (q : Q ∈ unitary (Operator Answers))
    (c : Sharp C) (e : Sharp E) (r : GroundRelation.density S) :
    book (encode P C) (encode Q E) S ≠ target := by
  intro h
  have m := floor_clock p q c e r
  rw [h] at m
  linarith

end ClockFlow.Interference
