import ClockFlow.SeparatedLocal

/-! Summing the last label coherently recovers a transported first
cross block. This works even if the competing account has a different
last question or a different source. -/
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

omit [DecidableEq L] [DecidableEq D] [Fintype L] in
theorem last_sum (q : Sharp Q) (P : L → Operator I) (U : Operator I) (a : L) :
    ∑ b, chain P U Q (a,b)=U*P a := by
  simp only [chain,← Matrix.sum_mul,show ∑ i, Q i=1 from q.full,Matrix.one_mul]

omit [DecidableEq L] [DecidableEq D] in
theorem first_cross {T : D → Operator I} (c : Sharp C)
    (e : matchesAll (localPair C T) S (archive (chain P U Q) R))
    (q : Sharp Q) (u : U ∈ unitary (Operator I))
    {a g : L} (n : a≠g) : P a*R*(P g)ᴴ=0 := by
  have s : (U*P a)*R*(U*P g)ᴴ=0 := by
    rw [← last_sum q P U a,← last_sum q P U g,conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
    apply sum_eq_zero
    intro b _
    rw [Matrix.mul_sum]
    apply sum_eq_zero
    intro d _
    rw [← Unseen.built,← e]
    exact local_zero c _ _ n b d
  have t := congrArg (fun W => Uᴴ * W * U) s
  simp only [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_zero,Matrix.zero_mul,before u,
    Matrix.mul_one] at t
  rwa [← Matrix.mul_assoc Uᴴ U,before u,Matrix.one_mul,← Matrix.mul_assoc] at t

omit [DecidableEq L] [DecidableEq D] in
theorem necessary {T : D → Operator I} (c : Sharp C)
    (e : matchesAll (localPair C T) S (archive (chain P U Q) R))
    (p : Sharp P) (q : Sharp Q) (u : U ∈ unitary (Operator I)) (r : 0 ≤ R) :
    quiet P R := by
  have d := Partition.rows_of_diagonal p.full r
    (fun _ _ h => first_cross c e q u h)
  exact Partition.quiet_of_rows (nonneg_iff_posSemidef.mp r).isHermitian p d (fun _ => rfl)

end ClockFlow.Separated
