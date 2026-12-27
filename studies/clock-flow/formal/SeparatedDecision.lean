import ClockFlow.SeparatedTransport

/-! The same first-answer question can act on a separate coexisting
reference if and only if it preserves the initial source when unread.
A different last basis or extra hidden dimension cannot rescue a failure. -/
noncomputable section
namespace ClockFlow.Separated
open Matrix Finset Conserving
open Order (archive archive_block archive_density)
open Tag (ket state balance zero_sector complete)
open Partition (Sharp quiet)
open Unseen (matchesAll common)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R U A B : Operator I} {S : Operator (I × J)}
  {P : L → Operator I} {Q : D → Operator I} {C : L → Operator J}
  {M : Matrix I J ℂ}

def admitsPair (J : Type*) [Fintype J] [DecidableEq J]
    (P : L → Operator I) (U R : Operator I) (Q : D → Operator I) :=
  ∃ C : L → Operator J, ∃ T : D → Operator I, ∃ S : Operator (I × J),
    Sharp C ∧ Sharp T ∧ GroundRelation.density S ∧
      matchesAll (localPair C T) S (archive (chain P U Q) R)

omit [DecidableEq L] [DecidableEq D] in
theorem required (r : GroundRelation.density R) (p : Sharp P) (u : U ∈ unitary (Operator I))
    (q : Sharp Q) (h : admitsPair J P U R Q) : quiet P R := by
  obtain ⟨C,T,S,c,_,_,e⟩ := h
  exact necessary c e p q u r.1.nonneg

omit [DecidableEq L] [DecidableEq D] in
theorem equivalent (r : GroundRelation.density R) (p : Sharp P) (u : U ∈ unitary (Operator I))
    (q : Sharp Q) : admitsPair I P U R Q ↔ quiet P R :=
  ⟨required r p u q,fun c => ⟨P,Q,_,p,q,prepared_ok u r,together r c U Q⟩⟩

omit [DecidableEq L] in
theorem preserved (r : GroundRelation.density R) (p : Sharp P) :
    quiet P R ↔ Partition.unread P R=R := by
  constructor
  · intro c
    have z (i : L) : Partition.branch P R i=P i*R := by
      rw [Partition.branch,channel,show (P i)ᴴ=P i from (p.sharp i).isSelfAdjoint,
        Matrix.mul_assoc,← (c i).eq,← Matrix.mul_assoc,
        show P i*P i=P i from (p.sharp i).isIdempotentElem]
    rw [Partition.unread]
    simp_rw [z]
    rw [← Matrix.sum_mul,show ∑ i, P i=1 from p.full,Matrix.one_mul]
  intro h
  have k : Recall.error (Partition.branch P R) P=0 :=
    (Recall.perfect (Partition.source_of p.complete r) p.parent).mpr (p.recovers R)
  have t := Recall.resident (Partition.source_of p.complete r) p.parent k
  rwa [h] at t

end ClockFlow.Separated
