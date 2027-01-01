import ClockFlow.PhaseDiskBound

/-! Every vector in the ball has a two-component realization when all commands preserve the input. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

omit [DecidableEq I] in
theorem form_stays (c : ∀ i, Commute (F i) R) (x : G → ℝ) : Commute (form F x) R :=
  Commute.sum_left _ _ _ fun i _ => (c i).smul_left _

def like (X R : Operator I) := (1/2:ℝ) • (R+X*R)

theorem positive (r : 0≤R) (h : X.IsHermitian) (c : Commute X R)
    {s : ℝ} (k : X*X*R=s • R) (d : s≤1) : 0 ≤ like X R := by
  have p : 0 ≤ (1+X)*R*(1+X)ᴴ :=
    ((nonneg_iff_posSemidef.mp r).mul_mul_conjTranspose_same _).nonneg
  have e : like X R=(1/4:ℝ) • ((1+X)*R*(1+X)ᴴ+(1-s) • R) := by
    rw [like,conjTranspose_add,conjTranspose_one,h.eq,Matrix.add_mul,Matrix.one_mul,
      Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc X R,
      ← c.eq,← Matrix.mul_assoc X X,k]
    module
  rw [e]
  exact smul_nonneg (by norm_num) (add_nonneg p (smul_nonneg (sub_nonneg.mpr d) r))

def pieces (F : G → Operator I) (x : G → ℝ) (R : Operator I) (d : Bool) :=
  like (if d then form F x else -form F x) R

theorem pieces_positive (f : directions F R) (c : ∀ i, Commute (F i) R)
    (r : 0≤R) {x : G → ℝ} (d : size x≤1) (b : Bool) : 0≤pieces F x R b := by
  cases b
  · exact positive r (herm f x).neg (form_stays c x).neg_left
      (by simp only [Bool.false_eq_true,if_false,neg_mul_neg,square f]) d
  exact positive r (herm f x) (form_stays c x) (square f x) d

omit [DecidableEq I] in
theorem add (F : G → Operator I) (x : G → ℝ) (R : Operator I) :
    ∑ b, pieces F x R b=R := by
  simp only [Fintype.sum_bool,pieces,like,if_true,Bool.false_eq_true,if_false,Matrix.neg_mul]
  module

end ClockFlow.PhaseDisk
