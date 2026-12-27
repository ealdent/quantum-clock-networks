import ClockFlow.UnseenNecessary

/-! A coefficient factor for each visible block gives a family of
vectors. The ordinary traces are exactly their scalar products. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

omit [DecidableEq I] [DecidableEq J] in
omit [Fintype I] in
theorem reduce_pair (V W : Matrix I J ℂ) : forget (ket V * (ket W)ᴴ)=V*Wᴴ := by
  ext i j : 1
  simp only [forget,of_apply,Matrix.mul_apply,ket,conjTranspose_apply,Fintype.sum_unique]

omit [DecidableEq I] [DecidableEq J] in
theorem scalar_product (V W : Matrix I J ℂ) (i j : Unit) :
    ((ket V)ᴴ * ket W) i j=trace (W*Vᴴ) := by
  rw [← reduce_pair W V,trace_forget,trace_mul_comm]
  cases i
  cases j
  simp [trace]

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem orthogonal (m : factors M X) (q : scalarQuiet X) (i j : L) (n : i≠j) :
    (ket (M i))ᴴ * ket (M j)=0 := by
  ext a b : 1
  rw [scalar_product,m,q j i n.symm,zero_apply]

def atom (M : L → Matrix I J ℂ) (i : L) := fit (ket (M i)) (ket (M i))

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem acts (m : factors M X) (q : scalarQuiet X) (i j : L) (n : i≠j) :
    atom M i * ket (M j)=0 := by
  rw [atom,fit,Matrix.mul_assoc,orthogonal m q i j n,Matrix.mul_zero]

omit [DecidableEq I] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem pieces (m : factors M X) (q : scalarQuiet X) : Pieces (atom M) := by
  refine ⟨fun i => fit_projection _,?_⟩
  intro i j n
  change atom M i*(ket (M j)*_*_)=0
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,acts m q i j n,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [DecidableEq L] in
theorem ket_sum (M : L → Matrix I J ℂ) : ket (∑ i, M i)=∑ i, ket (M i) := by
  ext i j : 1
  simp only [ket,of_apply,Matrix.sum_apply]

end ClockFlow.Unseen
