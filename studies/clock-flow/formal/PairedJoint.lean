import ClockFlow.PairedCharge

/-! Two copies of the same record apparatus may have arbitrarily
correlated inputs. The signed expectation on that joint output is a
compression of a fixed exchange. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def two (K : L → Operator I) := stack K ⊗ₖ stack K
def pairRecord (K : L → Operator I) (T : Operator (I × I)) := two K*T*(two K)ᴴ

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem product_case (K : L → Operator I) (R S : Operator I) :
    pairRecord K (R ⊗ₖ S)=archive K R ⊗ₖ archive K S := by
  rw [pairRecord,two,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,archive,archive]

omit [DecidableEq L] in
theorem two_isometry (a : Tag.complete K) : (two K)ᴴ*two K=1 := by
  rw [two,conjTranspose_kronecker,← mul_kronecker_mul,Coherence.isometry a,one_kronecker_one]

omit [DecidableEq L] in
theorem joint_density {T : Operator (I × I)} (a : Tag.complete K) (t : GroundRelation.density T) :
    GroundRelation.density (pairRecord K T) := by
  refine ⟨t.1.mul_mul_conjTranspose_same _,?_⟩
  rw [pairRecord,trace_mul_cycle,two_isometry a,Matrix.one_mul,t.2]

omit [DecidableEq I] [DecidableEq L] in
theorem joint_read (T : Operator (I × I)) (K : L → Operator I) (E : Operator (Pair I L)) :
    dot E (pairRecord K T)=dot T ((two K)ᴴ*E*two K) := by
  rw [dot_symm, dot,dot,pairRecord,Matrix.mul_assoc (_*T),trace_mul_cycle,trace_mul_comm]

omit [DecidableEq I] [DecidableEq L] in
theorem arrange (s : I → L → I → L → ℂ) :
    ∑ i, ∑ a, ∑ j, ∑ b, s i a j b=∑ a, ∑ b, ∑ i, ∑ j, s i a j b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [show ∀ i, ∑ j, ∑ b, s i a j b=∑ b, ∑ j, s i a j b from fun i => sum_comm]
  rw [sum_comm]

end ClockFlow.Paired
