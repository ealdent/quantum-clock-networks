import ClockFlow.UnseenUniversal

/-! An undisturbed alternative can be obtained by discarding the
coherence of the pure hidden source. This keeps every visible block of
an archive already diagonal in the records. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

open Partition (branch unread)

omit [DecidableEq L] in
theorem dephase_ok (c : Sharp C) (s : GroundRelation.density S) :
    GroundRelation.density (unread C S) := by
  classical
  refine ⟨nonneg_iff_posSemidef.mp (Partition.source_of c.complete s).total,?_⟩
  have z := (Partition.mute_ok c.complete s).2
  rw [Partition.muted,trace_blockDiagonal] at z
  rw [unread,trace_sum]
  exact z

omit [DecidableEq L] in
theorem diagonal_action (c : Sharp C) (S : Operator (I × J)) (i : L) :
    C i*unread C S=branch C S i := by
  classical
  rw [unread,Matrix.mul_sum,sum_eq_single i]
  · exact c.recovers _ _
  · intro j _ n
    rw [branch,channel,← Matrix.mul_assoc,← Matrix.mul_assoc,c.orth i j n.symm,
      Matrix.zero_mul,Matrix.zero_mul]
  simp

omit [DecidableEq L] in
theorem dephase_quiet (c : Sharp C) (s : GroundRelation.density S) : quiet C (unread C S) :=
  Recall.resident (Partition.source_of c.complete s) c.parent
    (Partition.selected c.complete s c (diagonal_action c S))

omit [DecidableEq L] in
theorem dephase_matches (c : Sharp C) (s : GroundRelation.density S)
    (e : matchesAll C S X) (q : noCross X) : matchesAll C (unread C S) X := by
  intro i j
  by_cases h : i=j
  · subst j
    rw [diagonal_action c S,branch,channel,Matrix.mul_assoc (C i*S),
      show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint,
      show C i*C i=C i from (c.sharp i).isIdempotentElem,← e,
      show (C i)ᴴ=C i from (c.sharp i).isSelfAdjoint]
  rw [Partition.sharp_diagonal c (dephase_quiet c s) i j h,q i j h]
  ext a b : 1
  simp [forget]

theorem quiet_iff [Nonempty L] (x : GroundRelation.density X) :
    quietFit (I × L) X ↔ noCross X := by
  constructor
  · rintro ⟨C,S,c,_,t,e⟩
    exact must_vanish c t e
  intro q
  obtain ⟨C,S,c,s,e⟩ := (hidden_iff x).mpr (implies_scalarQuiet q)
  exact ⟨C,_,c,dephase_ok c s,dephase_quiet c s,dephase_matches c s e q⟩

end ClockFlow.Unseen
