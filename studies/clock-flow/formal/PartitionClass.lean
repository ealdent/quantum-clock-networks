import ClockFlow.CoherenceClocks

/-! An amplitude table whose unresolved sum is identity. The static
comparison is a single orthogonal partition that preserves the given source.
All conditions are on system matrices, including the remaining system. -/
noncomputable section
namespace ClockFlow.Partition
open Matrix Finset Conserving Order
open Answer (dot dot_sub dot_symm)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def resolves (K : L → Operator I) := ∑ i, K i=1
def diagonal (K : L → Operator I) (R : Operator I) := ∀ i j, i≠j → K i*R*(K j)ᴴ=0
def positiveRows (K : L → Operator I) (R : Operator I) := ∀ i, 0 ≤ K i*R

structure Sharp (C : L → Operator I) : Prop where
  sharp : ∀ i, IsStarProjection (C i)
  orth : ∀ i j, i≠j → C i*C j=0
  full : resolves C

def quiet (C : L → Operator I) (R : Operator I) := ∀ i, Commute (C i) R

def explains (K : L → Operator I) (R : Operator I) :=
  ∃ C, Sharp C ∧ quiet C R ∧ archive K R=archive C R

omit [DecidableEq L] in
theorem row_sum (k : resolves K) (R : Operator I) (i : L) :
    ∑ j, K i*R*(K j)ᴴ=K i*R := by
  rw [← Matrix.mul_sum,← conjTranspose_sum,show ∑ j, K j=1 from k,conjTranspose_one,Matrix.mul_one]

omit [DecidableEq L] in
theorem rows_of_diagonal (k : resolves K) (r : 0 ≤ R) (b : diagonal K R) :
    positiveRows K R := by
  intro i
  rw [← row_sum k R i,sum_eq_single i]
  · exact ((nonneg_iff_posSemidef.mp r).mul_mul_conjTranspose_same _).nonneg
  · exact fun j _ h => b i j (Ne.symm h)
  simp

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem blocks_of_equal (e : archive K R=archive T S) (i j : L) :
    K i*R*(K j)ᴴ=T i*S*(T j)ᴴ := by
  ext a b : 1
  rw [← archive_block,← archive_block,e]

omit [DecidableEq L] in
theorem sharp_diagonal (c : Sharp C) (x : quiet C R) : diagonal C R := by
  intro i j h
  rw [show (C j)ᴴ=C j from (c.sharp j).isSelfAdjoint,(x i).eq,Matrix.mul_assoc,
    c.orth i j h,Matrix.mul_zero]

omit [DecidableEq L] in
theorem diagonal_of_explains (e : explains K R) : diagonal K R := by
  obtain ⟨C,c,x,h⟩ := e
  intro i j n
  rw [blocks_of_equal h]
  exact sharp_diagonal c x _ _ n

end ClockFlow.Partition
