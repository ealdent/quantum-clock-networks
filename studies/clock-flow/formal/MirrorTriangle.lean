import ClockFlow.MirrorGram

/-! The only independence condition needed for the lower bound is a single commutation across the two proposals. -/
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

def loss (U X M : Operator I) := weight ((U-X)*M)/4

def bias (a : ℝ) := 1-2*a

theorem angle (m : weight M=1) (u : U ∈ unitary (Operator I)) (x : X ∈ unitary (Operator I)) :
    bias (loss U X M)=pairing (U*M) (X*M) := by
  rw [bias,loss,Matrix.sub_mul,sub_value,Repeat.unchanged_weight u,
    Repeat.unchanged_weight x,m]
  ring

theorem common (u : U ∈ unitary (Operator I)) (X Y : Operator I) :
    pairing (U*X) (U*Y)=pairing X Y := by
  rw [pairing,pairing,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ,before u,
    Matrix.mul_one]

omit [DecidableEq I] in
theorem opposite (n : X= -Y) (M : Operator I) :
    pairing X M= -pairing Y M := by
  rw [n,pairing,pairing,conjTranspose_neg,Matrix.neg_mul,trace_neg,Complex.neg_re]

theorem edges (m : weight M=1) (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (x : X ∈ unitary (Operator I)) (y : Y ∈ unitary (Operator I))
    (h : Commute V X) (n : (U*V+V*U)*M=0) :
    region (bias (loss U X M)) (bias (loss V Y M)) (bias (loss (U*V) (X*Y) M)) ∧
    4*(loss U X M+loss V Y M+loss (U*V) (X*Y) M)-3=
      weight (V*X*M-(V*U*M+X*Y*M)) := by
  have i : pairing (V*X*M) (V*U*M)=bias (loss U X M) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc V U,common v,angle m u x,symmetric]
  have j : pairing (V*X*M) (X*Y*M)=bias (loss V Y M) := by
    rw [h.eq,Matrix.mul_assoc,Matrix.mul_assoc X Y,common x,angle m v y]
  have k : pairing (V*U*M) (X*Y*M)= -bias (loss (U*V) (X*Y) M) := by
    rw [Matrix.add_mul,add_eq_zero_iff_eq_neg'] at n
    rw [opposite n,angle m ((unitary _).mul_mem u v) ((unitary _).mul_mem x y)]
  have a := (Repeat.unchanged_weight ((unitary _).mul_mem v x) M).trans m
  have b := (Repeat.unchanged_weight ((unitary _).mul_mem v u) M).trans m
  have c := (Repeat.unchanged_weight ((unitary _).mul_mem x y) M).trans m
  constructor
  · simpa only [i,j,k,neg_neg] using gram a b c
  rw [← triangle a b c,i,j,k,bias,bias,bias]
  ring

end ClockFlow.MirrorRegion
