import ClockFlow.RemoteFactor

/-! A comparison with arbitrary readout on the visible side. Bra and ket can use different questions. -/
noncomputable section
namespace ClockFlow.Remote
open Matrix Finset Conserving
open Order (archive gram branches preserves)
open Tag (ket complete balance)
open Partition (branch unread)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R B A : Operator I} {S : Operator (I × J)}
  {K : L → Operator I} {W : L → Operator J} {H : D → Operator I}
  {F : G → L → Operator I} {V : G → L → Operator J}

def fits (V : G → L → Operator J) (S : Operator (I × J))
    (F : G → L → Operator I) (R : Operator I) :=
  ∀ s t i j (A C : Operator I),
    forget ((A ⊗ₖ V s i)*S*(C ⊗ₖ V t j)ᴴ)=(A*F s i)*R*(C*F t j)ᴴ

omit [DecidableEq L] in
theorem equal_marginal (v : ∀ s, complete (V s)) (f : fits V S F R) (s : G) :
    unread (F s) R=forget S := by
  apply required (v s)
  intro i
  simpa only [Matrix.one_mul] using f s s i i 1 1

omit [DecidableEq L] [Fintype L] in
theorem pair (N : G → L → Operator I)
    (e : ∀ s i, CFC.sqrt B*(N s i)ᴴ=F s i*CFC.sqrt R)
    (s : G) (i : L) (A : Operator I) :
    (A ⊗ₖ mirror (N s) i)*ket (CFC.sqrt B)=ket (A*F s i*CFC.sqrt R) := by
  rw [mirror,Tag.ket_product,Matrix.mul_assoc,e s i,Matrix.mul_assoc]

omit [DecidableEq L] [Fintype L] in
theorem cross (r : 0≤R) (N : G → L → Operator I)
    (e : ∀ s i, CFC.sqrt B*(N s i)ᴴ=F s i*CFC.sqrt R) :
    fits (fun s => mirror (N s)) (common B) F R := by
  intro s t i j A C
  rw [common,Separated.between _ _ _ _ _ (pair N e s i A) (pair N e t j C),
    conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (A*F s i),Repeat.root_gram r]

theorem common_ok (b : GroundRelation.density B) :
    GroundRelation.density (common B) ∧ forget (common B)=B := by
  constructor
  · exact Tag.state_density (Coherence.gram_weight (by rwa [Repeat.root_gram b.1.nonneg]))
  rw [common,Tag.state,Unseen.reduce_pair,Repeat.root_gram b.1.nonneg]

end ClockFlow.Remote
