import ClockFlow.SeparatedPair

/-! A single pure source for all pairs of questions. Put the fixed
unitary in the coefficients of the shared state. The visible and hidden
projectors themselves depend only on their own setting. -/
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

def prepared (U R : Operator I) := state (U*CFC.sqrt R)

theorem prepared_ok (u : U ∈ unitary (Operator I)) (r : GroundRelation.density R) :
    GroundRelation.density (prepared U R) := by
  apply Tag.state_density
  rw [Repeat.unchanged_weight u]
  exact Coherence.gram_weight (by rwa [Repeat.root_gram r.1.nonneg])

omit [DecidableEq L] [DecidableEq D] [Fintype L] [Fintype D] in
theorem prepared_move (r : GroundRelation.density R) (c : quiet P R)
    (U : Operator I) (Q : D → Operator I) (i : L × D) :
    localPair P Q i * ket (U*CFC.sqrt R)=ket (Unseen.small (chain P U Q) R i) := by
  rw [localPair,Tag.ket_product,Unseen.small,chain]
  have h := sqrt_commutes r.1 (c i.1).symm
  simp only [Matrix.mul_assoc,h.eq]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq D] [Fintype L] [Fintype D] in
theorem witnessed {N : Matrix I J ℂ}
    {Y : Operator (I × (L × D))} {T : (L × D) → Operator (I × J)}
    {F : L × D → Matrix I J ℂ} (m : Unseen.factors F Y)
    (z : ∀ i, T i * ket N=ket (F i)) :
    matchesAll T (state N) Y := by
  intro i j
  rw [state,← Matrix.mul_assoc,z i,Matrix.mul_assoc,← conjTranspose_mul,z j,Unseen.reduce_pair,m]

omit [DecidableEq L] [DecidableEq D] [Fintype L] [Fintype D] in
theorem together (r : GroundRelation.density R) (c : quiet P R)
    (U : Operator I) (Q : D → Operator I) :
    matchesAll (localPair P Q) (prepared U R) (archive (chain P U Q) R) :=
  witnessed (Unseen.factor_archive _ r.1.nonneg) (prepared_move r c U Q)

theorem prepared_zero (r : GroundRelation.density R) (a : Commute A R) (b : Commute A U) :
    balance A A * prepared U R=0 := by
  have x := zero_sector (b.mul_right (sqrt_commutes r.1 a.symm).symm).eq
  rw [prepared,state,← Matrix.mul_assoc,x,Matrix.zero_mul]

omit [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D] in
theorem local_stays (x : ∀ i, Commute A (P i)) (y : ∀ i, Commute A (Q i)) (i : L × D) :
    Commute (balance A A) (localPair P Q i) :=
  Tag.preserve_charge (y _) (x _)

end ClockFlow.Separated
