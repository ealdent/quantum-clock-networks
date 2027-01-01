import ClockFlow.PartitionDecision

/-! Erase the labels and hand only the remaining system to a reader.
A label still readable there will have an alternative sharp description. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def branch (K : L → Operator I) (R : Operator I) (i : L) := channel (K i) R

def unread (K : L → Operator I) (R : Operator I) := ∑ i, branch K R i

def readable (K : L → Operator I) (R : Operator I) :=
  ∃ G, Answer.parent G ∧ Recall.error (branch K R) G=0

def single (K : L → Operator I) (R : Operator I) :=
  ∃ C S, Sharp C ∧ archive K R=archive C S

omit [DecidableEq L] in
theorem source_of (a : Tag.complete K) (r : GroundRelation.density R) :
    Recall.source (branch K R) (unread K R) := by
  classical
  refine ⟨fun _ => channel_pos r.1.nonneg _,rfl,?_⟩
  have h := (mute_ok a r).2
  rw [muted,trace_blockDiagonal] at h
  rw [Recall.mass,unread,trace_sum,show ∑ i, trace (branch K R i)=1 from h,Complex.one_re]

omit [DecidableEq L] in
theorem Sharp.parent (c : Sharp C) : Answer.parent C :=
  ⟨fun i => (c.sharp i).nonneg,c.full⟩

omit [DecidableEq L] in
theorem Sharp.recovers (c : Sharp C) (S : Operator I) (i : L) :
    C i*branch C S i=branch C S i := by
  rw [branch,channel,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show C i*C i=C i from (c.sharp i).isIdempotentElem]

omit [DecidableEq L] in
theorem single_implies_readable (a : Tag.complete K) (r : GroundRelation.density R)
    (e : single K R) : readable K R := by
  obtain ⟨C,S,c,h⟩ := e
  refine ⟨C,c.parent,(Recall.perfect (source_of a r) c.parent).mpr fun i => ?_⟩
  rw [show branch K R i=branch C S i from blocks_of_equal h i i]
  exact c.recovers _ _

omit [DecidableEq L] in
theorem apart_of_readable (a : Tag.complete K) (r : GroundRelation.density R)
    (e : readable K R) : ∀ i j, i≠j → branch K R i * branch K R j=0 := by
  obtain ⟨G,g,y⟩ := e
  exact Recall.exclusive (source_of a r) g y

end ClockFlow.Partition
