import ClockFlow.PairedQuestions

/-! Two independent copies as one density. An additive conservation
law, or its exact zero sector, is inherited by this pair. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def charge (A : Operator I) := A ⊗ₖ (1:Operator I)+(1:Operator I) ⊗ₖ A

theorem duplicate (r : GroundRelation.density R) : GroundRelation.density (R ⊗ₖ R) := by
  constructor
  · have h := posSemidef_self_mul_conjTranspose (CFC.sqrt R ⊗ₖ CFC.sqrt R)
    rwa [conjTranspose_kronecker,← mul_kronecker_mul,Repeat.root_gram r.1.nonneg] at h
  have q : trace (R ⊗ₖ R)=trace R * trace R := by
    simp only [trace,diag_apply,Fintype.sum_prod_type,kroneckerMap_apply,sum_mul,mul_sum]
    rw [sum_comm]
  rw [q,r.2,mul_one]

theorem duplicate_stays (k : Commute A R) : Commute (charge A) (R ⊗ₖ R) := by
  rw [Commute,SemiconjBy,charge,Matrix.add_mul,Matrix.mul_add]
  simp only [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,k.eq]

theorem duplicate_zero (k : A*R=0) : charge A*(R ⊗ₖ R)=0 := by
  rw [charge,Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,k,zero_kronecker,
    kronecker_zero,add_zero]

omit [DecidableEq I] [DecidableEq L] in
theorem reorder (s : I → L → I → L → ℝ) :
    ∑ i, ∑ a, ∑ j, ∑ b, s i a j b=∑ a, ∑ b, ∑ i, ∑ j, s i a j b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [show ∀ i, ∑ j, ∑ b, s i a j b=∑ b, ∑ j, s i a j b from fun i => sum_comm]
  rw [sum_comm]

omit [DecidableEq I] in
theorem overlap (A B : Operator I) :
    ∑ i, ∑ j, (A j i * B i j).re=dot A B := by
  rw [sum_comm]
  simp only [dot,trace,diag_apply,Matrix.mul_apply,Complex.re_sum]

omit [DecidableEq I] in
theorem size (A : Operator I) :
    ∑ i, ∑ j, (Aᴴ j i*A i j).re=Tag.weight A := by
  rw [sum_comm]
  simp only [Tag.weight,trace,diag_apply,Matrix.mul_apply,Complex.re_sum]

end ClockFlow.Paired
