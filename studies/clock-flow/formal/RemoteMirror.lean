import ClockFlow.RemoteMarginal

/-! Move a complete family across a matched ket using the complex conjugate matrices. -/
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

def mirror (K : L → Operator I) (i : L) := ((K i)ᴴ)ᵀ

omit [DecidableEq L] in
theorem mirror_ok (k : complete K) : complete (mirror K) := by
  have q := congrArg Matrix.transpose (show ∑ i, (K i)ᴴ*K i=1 from k)
  rw [transpose_sum,transpose_one] at q
  simp_rw [Matrix.transpose_mul] at q
  have e (i : L) : (mirror K i)ᴴ=(K i)ᵀ := by
    exact congrArg Matrix.transpose (conjTranspose_conjTranspose (K i))
  unfold complete
  simp_rw [e]
  exact q

omit [Fintype L] [DecidableEq L] [DecidableEq I] in
theorem mirror_preserves (a : A.IsHermitian) (h : ∀ i, Commute A (K i)) (i : L) :
    Commute Aᵀ (mirror K i) := by
  rw [Commute,SemiconjBy,mirror,← Matrix.transpose_mul,← Matrix.transpose_mul,
    Order.reverse a a (h i).eq]

theorem implement_mirror (k : complete K) (a : ∀ d, (H d).IsHermitian)
    (h : ∀ d i, Commute (H d) (K i)) (p : L) :
    ∃ Z, Order.legal (fun d (_ : L) => (H d)ᵀ) Z ∧ branches p Z=mirror K := by
  have t (d : D) : ((H d)ᵀ).IsHermitian := congrArg Matrix.transpose (a d).eq
  exact Order.fresh (E:=fun d => (H d)ᵀ) (fun _ => rfl) t (fun i _ => t i)
    (fun d i => (mirror_preserves (a d) (h d) i).eq) (mirror_ok k)

end ClockFlow.Remote
