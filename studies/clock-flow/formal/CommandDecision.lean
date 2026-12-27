import ClockFlow.CommandSource

/-! The records-only and whole-system tests have the same answer with a free hidden register. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

def asRecords (J : Type*) [Fintype J] [DecidableEq J]
    (F : G → L → Operator I) (R : Operator I) :=
  ∃ (C : G → L → Operator J), ∃ S, GroundRelation.density S ∧ (∀ s, Sharp (C s)) ∧ records C S F R

def asFull (J : Type*) [Fintype J] [DecidableEq J]
    (F : G → L → Operator I) (R : Operator I) :=
  ∃ (P : G → L → Operator (I × J)), ∃ Y, GroundRelation.density Y ∧
    (∀ s, Sharp (P s)) ∧ full P Y F R

omit [DecidableEq L] in
theorem needed (r : GroundRelation.density R) (h : asRecords J F R) :
    consistent F R := by
  obtain ⟨_,_,_,c,q⟩ := h
  exact necessary r.1.nonneg c q

omit [DecidableEq L] in
theorem fewer (h : asFull J F R) : asRecords (I × J) F R := by
  obtain ⟨_,_,x,c,q⟩ := h
  exact ⟨_,_,x,c,reduce q⟩

theorem decision (s₀ : G) (p : L) (r : GroundRelation.density R) (k : ∀ s, complete (F s)) :
    asFull I F R ↔ consistent F R := by
  refine ⟨fun h => needed r (fewer h),fun e => ?_⟩
  exact ⟨_,_,(valid r k e s₀ p).1,fun s => (valid r k e s p).2,whole r e s₀ p⟩

theorem upgrade (s₀ : G) (p : L) (r : GroundRelation.density R) (k : ∀ s, complete (F s))
    (h : asRecords J F R) : asFull I F R :=
  (decision s₀ p r k).mpr (needed r h)

end ClockFlow.Commands
