import ClockFlow.MirrorBias

/-! An extra two-dimensional neutral register lets one pure source and two fixed unitary controls realize the whole error region. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

def flag (M : Operator I) : Matrix I (I × Bool) ℂ :=
  Matrix.of fun i j => if j.2 then 0 else M i j.1

def hidden (U : Operator I) (P : Operator Bool) := Uᵀ ⊗ₖ P

def source (R : Operator I) := Tag.state (flag (CFC.sqrt R))

omit [DecidableEq I] in
theorem reduce (M : Operator I) : flag M*(flag M)ᴴ=M*Mᴴ := by
  ext i j : 1
  simp [Matrix.mul_apply,flag,Fintype.sum_prod_type]

theorem source_ok (r : GroundRelation.density R) :
    GroundRelation.density (source R) ∧ forget (source R)=R := by
  have g : flag (CFC.sqrt R)*(flag (CFC.sqrt R))ᴴ=R := by
    rw [reduce,Repeat.root_gram r.1.nonneg]
  constructor
  · apply Tag.state_density
    rw [weight,trace_mul_comm,g,r.2,Complex.one_re]
  rw [source,Tag.state,Unseen.reduce_pair,g]

theorem valid (u : U ∈ unitary (Operator I)) {P : Operator Bool}
    (p : P ∈ unitary (Operator Bool)) : hidden U P ∈ unitary (Operator (I × Bool)) := by
  apply unitary.mem_iff.mpr
  change (hidden U P)ᴴ*hidden U P=1 ∧ hidden U P*(hidden U P)ᴴ=1
  have a := MirrorOrder.transposed u
  rw [hidden,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    before a,after a,before p,after p,one_kronecker_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] in
theorem combine (U V : Operator I) (P Q : Operator Bool) :
    hidden U P*hidden V Q=hidden (V*U) (P*Q) := by
  rw [hidden,hidden,← mul_kronecker_mul,← Matrix.transpose_mul]; rfl

omit [DecidableEq I] in
theorem multiply (M U : Operator I) (P : Operator Bool) (i j : I) :
    (flag M*(hidden U P)ᵀ) i (j,false)=P false false*(M*U) i j := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool,flag,hidden,
    transpose_apply,of_apply,kroneckerMap_apply,Bool.false_eq_true,if_false,if_true,
    zero_mul,zero_add,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

omit [DecidableEq I] in
theorem corner (M U : Operator I) (P : Operator Bool) :
    flag M*(hidden U P)ᵀ*(flag M)ᴴ=P false false • (M*U*Mᴴ) := by
  ext i j : 1
  rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.mul_apply,Fintype.sum_prod_type,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Fintype.sum_bool,multiply]
  simp [flag,mul_assoc]

end ClockFlow.MirrorRegion
