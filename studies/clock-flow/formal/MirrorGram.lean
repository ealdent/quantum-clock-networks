import ClockFlow.MirrorDecision

/-! Three sides measured from three unit vectors. A real Gram determinant and a sharp bound on the sum. -/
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

def region (p q r : ℝ) :=
  p^2≤1 ∧ q^2≤1 ∧ (r+p*q)^2≤(1-p^2)*(1-q^2)

omit [DecidableEq I] in
theorem residual (m : weight M=1) (x : weight X=1) :
    weight (X-pairing M X • M)=1-pairing M X^2 := by
  have h := Recall.square X M 1 (pairing M X)
  rw [one_smul,m,x,symmetric X M] at h
  rw [h]
  ring

omit [DecidableEq I] in
theorem projected (m : weight M=1) (X Y : Operator I) :
    pairing (X-pairing M X • M) (Y-pairing M Y • M)=
      pairing X Y-pairing M X*pairing M Y := by
  rw [difference,scaled,symmetric _ Y,difference,scaled,symmetric (X-_) M,
    difference,scaled,diagonal_pair,m,symmetric Y M,symmetric Y X]
  ring

omit [DecidableEq I] in
theorem gram (m : weight M=1) (x : weight X=1) (y : weight Y=1) :
    region (pairing M X) (pairing M Y) (-pairing X Y) := by
  have i := Recall.cauchy M X
  have j := Recall.cauchy M Y
  rw [m,x,mul_one] at i
  rw [m,y,mul_one] at j
  refine ⟨i,j,?_⟩
  have h := Recall.cauchy (X-pairing M X • M) (Y-pairing M Y • M)
  rw [projected m,residual m x,residual m y] at h
  rw [show -pairing X Y+pairing M X*pairing M Y= -(pairing X Y-pairing M X*pairing M Y) by ring,neg_sq]
  exact h

omit [DecidableEq I] in
theorem triangle (m : weight M=1) (x : weight X=1) (y : weight Y=1) :
    3-2*(pairing M X+pairing M Y-pairing X Y)=weight (M-(X+Y)) := by
  rw [sub_value,sum_value,m,x,y,Recall.together]
  ring

end ClockFlow.MirrorRegion
