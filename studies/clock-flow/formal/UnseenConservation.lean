import ClockFlow.UnseenQuiet

/-! The hidden completion works simultaneously for the given charges.
Discarding a phase between labels leaves their exact zero constraints
intact. The reference for a table can be as small as the original system. -/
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

omit [DecidableEq L] in
omit [DecidableEq I] [DecidableEq J] in
theorem ignore_kernel (k : ∀ i, Commute Z (C i)) (z : Z*S=0) : Z*Partition.unread C S=0 := by
  rw [Partition.unread,Matrix.mul_sum]
  apply sum_eq_zero
  intro i _
  rw [Partition.branch,channel,← Matrix.mul_assoc,← Matrix.mul_assoc,(k i).eq,
    Matrix.mul_assoc _ Z S,z,Matrix.mul_zero,Matrix.zero_mul]

theorem quiet_universal [Nonempty L] (x : GroundRelation.density X) (q : noCross X) :
    ∃ (C : L → Operator (I × (I × L))), ∃ S,
      Sharp C ∧ GroundRelation.density S ∧ quiet C S ∧ matchesAll C S X ∧
        ∀ A : Operator I, A.IsHermitian → Commute (lift L A) X →
          balance A (lift L A)*S=0 ∧ ∀ i, Commute (balance A (lift L A)) (C i) := by
  obtain ⟨C,S,c,s,e,b⟩ := universal x (implies_scalarQuiet q)
  refine ⟨C,_,c,dephase_ok c s,dephase_quiet c s,dephase_matches c s e q,?_⟩
  intro A a k
  obtain ⟨z,t⟩ := b A a k
  exact ⟨ignore_kernel t z,t⟩

theorem small_universal [Nonempty L] (k : complete K) (r : GroundRelation.density R)
    (q : scalarQuiet (archive K R)) :
    ∃ (C : L → Operator (I × I)), ∃ S,
      Sharp C ∧ GroundRelation.density S ∧ matchesAll C S (archive K R) ∧
        ∀ A : Operator I, A.IsHermitian → Commute A R → (∀ i, Commute A (K i)) →
          balance A A*S=0 ∧ ∀ i, Commute (balance A A) (C i) := by
  let p := Classical.arbitrary L
  obtain ⟨c,s,e⟩ := realized (factor_archive K r.1.nonneg) q (archive_density k r) p
  refine ⟨_,_,c,s,e,?_⟩
  intro A a z t
  apply conserve a a _ p
  intro i
  exact ((t i).mul_right (sqrt_commutes r.1 z.symm).symm).eq

end ClockFlow.Unseen
