import ClockFlow.PhaseDiskConstruction

/-! Use the same two real signs for all settings. Every point of the ball is attained exactly. -/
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

def signs (G : Type*) (_ : G) (b : Bool) : ℂ := if b then 1 else -1

omit [Fintype G] in
theorem signs_ok (i : G) (b : Bool) : ‖signs G i b‖=1 := by
  cases b <;> simp [signs]

theorem axis (f : directions F R) (r : GroundRelation.density R)
    (c : ∀ i, Commute (F i) R) (x : G → ℝ) (i : G) :
    dot (form F x*R) (F i)=x i := by
  have e := congrArg (fun M : Operator I => (trace M).re) (pair f x i)
  dsimp only at e
  rw [Matrix.add_mul,trace_add,Complex.add_re,Matrix.mul_assoc (F i),
    trace_mul_comm (F i),Matrix.mul_assoc (form F x) (F i),
    (c i).eq,← Matrix.mul_assoc (form F x) R,trace_smul,r.2,
    Complex.smul_re,Complex.one_re,smul_eq_mul] at e
  unfold dot
  linarith

theorem realize (f : directions F R) (r : GroundRelation.density R)
    (c : ∀ i, Commute (F i) R) (x : G → ℝ) :
    vector F (signs G) (pieces F x R)=x := by
  funext i
  simp only [vector,bias,Fintype.sum_bool,signs,if_true,Bool.false_eq_true,if_false,
    Complex.neg_re,Complex.one_re,pieces,like,
    Matrix.neg_mul]
  rw [dot_symm _ (F i),dot_symm _ (F i),scale_score,scale_score,add_score,add_score]
  have a := axis f r c x i
  rw [dot_symm] at a
  have n : dot (F i) (-(form F x*R))= -dot (F i) (form F x*R) := by
    rw [dot,dot,Matrix.mul_neg,trace_neg,Complex.neg_re]
  rw [n,a]
  ring

end ClockFlow.PhaseDisk
