import ClockFlow.UnseenCharge

/-! Every density admits a coefficient factor with hidden dimension
at most the dimension of the full visible record. Take row blocks of its
positive square root. -/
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

def rows (X : Operator (I × L)) (a : L) : Matrix I (I × L) ℂ :=
  Matrix.of fun i j => X (i,a) j

def canonical (X : Operator (I × L)) := rows (CFC.sqrt X)

omit [DecidableEq I] [DecidableEq L] in
theorem product_rows (X : Operator (I × L)) (a b : L) :
    rows X a*(rows X b)ᴴ=block (X*Xᴴ) a b := by
  ext i j : 1
  simp only [rows,block,of_apply,Matrix.mul_apply,conjTranspose_apply]

theorem gives (x : 0≤X) : factors (canonical X) X := by
  intro a b
  rw [canonical,product_rows,Repeat.root_gram x]

def lift (L : Type*) [DecidableEq L] (A : Operator I) :=
  blockDiagonal (fun _ : L => A)

omit [DecidableEq I] in
theorem left_rows (X : Operator (I × L)) (A : Operator I) (a : L) :
    A*rows X a=rows (lift L A*X) a := by
  ext i j : 1
  simp [Matrix.mul_apply,rows,lift,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

omit [DecidableEq I] [DecidableEq L] in
theorem right_rows (X Y : Operator (I × L)) (a : L) :
    rows X a*Y=rows (X*Y) a := by
  ext i j : 1
  simp only [rows,Matrix.mul_apply,of_apply]

theorem stationary (x : 0≤X) (k : Commute (lift L A) X) :
    ∀ i, A*canonical X i=canonical X i*lift L A := by
  intro i
  rw [canonical,left_rows,right_rows,(sqrt_commutes (nonneg_iff_posSemidef.mp x) k.symm).eq]

end ClockFlow.Unseen
