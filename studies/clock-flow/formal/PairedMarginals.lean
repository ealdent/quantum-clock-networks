import ClockFlow.PairedQubit

/-! A correlation and a product can have the same two marginals.
No statistic of either individual system detects the difference. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

open Coherence (blend blend_score)

theorem local_product (r : GroundRelation.density R) (A : Operator I) :
    dot (R ⊗ₖ R) (A ⊗ₖ (1:Operator I))=dot R A ∧
    dot (R ⊗ₖ R) ((1:Operator I) ⊗ₖ A)=dot R A := by
  simp only [dot,← mul_kronecker_mul,trace_kronecker,r.2,one_mul,mul_one,and_self]

def correlated (R S : Operator I) := blend (1/2) (R ⊗ₖ R) (S ⊗ₖ S)

theorem correlation_ok (r : GroundRelation.density R) (s : GroundRelation.density S) :
    GroundRelation.density (correlated R S) :=
  Coherence.blend_ok (by norm_num) (by norm_num) (duplicate r) (duplicate s)

theorem local_mixture (r : GroundRelation.density R) (s : GroundRelation.density S)
    (A : Operator I) :
    dot (correlated R S) (A ⊗ₖ (1:Operator I))=dot (blend (1/2) R S) A ∧
    dot (correlated R S) ((1:Operator I) ⊗ₖ A)=dot (blend (1/2) R S) A := by
  simp only [correlated,blend_score,(local_product r A).1,(local_product s A).1,
    (local_product r A).2,(local_product s A).2,and_self]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem correlated_record (R S : Operator I) (K : L → Operator I) :
    pairRecord K (correlated R S)=correlated (archive K R) (archive K S) := by
  rw [correlated,correlated,← product_case,← product_case]
  simp only [pairRecord,blend,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

end ClockFlow.Paired
