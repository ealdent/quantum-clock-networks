import ClockFlow.OrderEither

/-! A single stationary matrix contains the output system and all
records. Its off-diagonal blocks retain relative phase information. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

def archive (K : L → Operator I) (X : Operator I) := stack K * X * (stack K)ᴴ

omit [DecidableEq L] in
theorem archive_density (k : complete K) (x : GroundRelation.density X) :
    GroundRelation.density (archive K X) := by
  refine ⟨x.1.mul_mul_conjTranspose_same _,?_⟩
  rw [archive,trace_mul_cycle,stack_gram,show gram K=1 from k,Matrix.one_mul,x.2]

omit [DecidableEq I] [Fintype L] [DecidableEq L] in
theorem archive_block (K : L → Operator I) (X : Operator I) (a b : L) (i j : I) :
    archive K X (i,a) (j,b)=(K a*X*(K b)ᴴ) i j := by
  simp only [archive,Matrix.mul_apply,stack,of_apply,conjTranspose_apply]

omit [DecidableEq I] in
theorem archive_preserves (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (k : preserves E C K) (i : D)
    (x : Commute (E i) X) : Commute (blockDiagonal (C i)) (archive K X) := by
  have a := (stack_charge i).mpr (k i)
  have r := reverse (h i) (charge_herm (c i)) a
  rw [Commute,SemiconjBy,archive,← Matrix.mul_assoc,← Matrix.mul_assoc,a,
    Matrix.mul_assoc _ (E i) X,x.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ (E i),
    ← r]
  simp only [Matrix.mul_assoc]

theorem pure_code [Nonempty I] (k : complete K) (e : preserves E C K) (i : D) :
    weight (stack K * bell I)=1 ∧
    balance (blockDiagonal (C i)) (E i) * ket (stack K * bell I)=0 := by
  constructor
  · rw [weight,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (stack K)ᴴ,
      stack_gram,show gram K=1 from k,Matrix.mul_one]
    exact bell_unit I
  apply zero_sector
  rw [← Matrix.mul_assoc,(stack_charge i).mpr (e i),Matrix.mul_assoc,bell_matches,
    Matrix.mul_assoc]

end ClockFlow.Order
