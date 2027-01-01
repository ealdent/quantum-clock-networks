import ClockFlow.OrbitSquareRoot

/-! Any invertible change of coordinates intertwining operators and
their adjoints gives a unitary one in the same commutant. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}

def matchesAll (f g : P → Operator I) (X : Operator I) :=
  ∀ i, X*f i=g i*X ∧ X*(f i)ᴴ=(g i)ᴴ*X

omit [DecidableEq I] in
theorem matchesAll.gram (h : matchesAll f g X) (i : P) : Commute (Xᴴ*X) (f i) := by
  have k := congrArg Matrix.conjTranspose (h i).2
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at k
  rw [Commute,SemiconjBy,Matrix.mul_assoc,(h i).1,← Matrix.mul_assoc,← k,Matrix.mul_assoc]

theorem polar_matches (s : selfClosed S) (a : X ∈ central S) (u : IsUnit X)
    (h : matchesAll f g X) :
    ∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ ∀ i, U*f i=g i*U := by
  obtain ⟨B,_,b,c⟩ := undo_root u
  have k := congrArg Matrix.conjTranspose b
  rw [conjTranspose_mul,(square_root X).1.eq,conjTranspose_one] at k
  have w : (X*B)ᴴ*(X*B)=1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,
      ← (square_root X).2,← Matrix.mul_assoc,k,Matrix.one_mul,b]
  have r : B ∈ central S := fun Q q => c Q (central_mul (central_adj s a) a _ q)
  refine ⟨_,unitary.mem_iff.mpr ⟨w,Matrix.mul_eq_one_comm.mp w⟩,central_mul a r,?_⟩
  intro i
  rw [Matrix.mul_assoc,(c (f i) (h.gram i)).eq,← Matrix.mul_assoc,(h i).1,Matrix.mul_assoc]

theorem conjugate_iff (u : U ∈ unitary (Operator I)) :
    channel U A=B ↔ U*A=B*U := by
  rw [channel]
  constructor
  · intro e
    rw [← e,Matrix.mul_assoc _ Uᴴ,before u,Matrix.mul_one]
  intro e
  rw [e,Matrix.mul_assoc,after u,Matrix.mul_one]

theorem unitary_matches (u : U ∈ unitary (Operator I)) (h : ∀ i, channel U (f i)=g i) :
    matchesAll f g U := by
  intro i
  refine ⟨(conjugate_iff u).mp (h i),(conjugate_iff u).mp ?_⟩
  rw [← h,channel,channel,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

end ClockFlow.Conserving
