import ClockFlow.SeparatedNecessary

/-! When the whole unitary leaves the density alone, the very same
purification works across insertions too. Only the reference question
carries the insertion setting. -/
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

def transport (U : Operator I) (P : L → Operator I) := fun i => channel U (P i)

omit [DecidableEq L] in
theorem move_sharp (p : Sharp P) (u : U ∈ unitary (Operator I)) : Sharp (transport U P) := by
  constructor
  · intro i
    have t := Repeat.other_sharp (p.sharp i) (show Uᴴ ∈ unitary (Operator I) from
      unitary.star_mem u)
    simpa only [Repeat.other,conjTranspose_conjTranspose] using t
  · intro a b n
    simp only [transport,channel,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U,before u,Matrix.one_mul,← Matrix.mul_assoc (P a) (P b),p.orth a b n]
    simp
  rw [Partition.resolves]
  simp only [transport,channel,← Matrix.sum_mul,← Matrix.mul_sum,
    show ∑ i, P i=1 from p.full,Matrix.mul_one,after u]

omit [Fintype L] [DecidableEq L] in
omit [DecidableEq I] in
theorem move_commutes (a : A.IsHermitian) (c : Commute A U) (k : ∀ i, Commute A (P i))
    (i : L) : Commute A (transport U P i) :=
  (c.mul_right (k i)).mul_right (Order.reverse a a c.eq).symm

omit [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D] in
theorem common_move (r : GroundRelation.density R) (c : quiet P R)
    (z : Commute U R) (Q : D → Operator I) (i : L × D) :
    localPair (transport U P) Q i*ket (CFC.sqrt R)=
      ket (Unseen.aligned (chain P U Q) R U i) := by
  have t := sqrt_commutes r.1 z.symm
  have h := sqrt_commutes r.1 (c i.1).symm
  rw [localPair,Tag.ket_product,Unseen.aligned,Unseen.small,chain,transport,channel]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (CFC.sqrt R) U,t.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.sqrt R) (P i.1),h.eq]
  simp only [Matrix.mul_assoc]

omit [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D] in
theorem common_match (r : GroundRelation.density R) (c : quiet P R)
    (u : U ∈ unitary (Operator I)) (z : Commute U R) (Q : D → Operator I) :
    matchesAll (localPair (transport U P) Q) (common R) (archive (chain P U Q) R) :=
  witnessed (Unseen.aligned_factors _ r.1.nonneg u) (common_move r c z Q)

end ClockFlow.Separated
