import ClockFlow.PhaseDiskVariance

/-! Every finite distribution of arbitrary phases lies inside the same Euclidean ball. -/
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

def vector (F : G → Operator I) (Z : G → D → ℂ) (W : D → Operator I) :=
  fun i => bias (F i) (Z i) W

theorem table (f : directions F R) (r : GroundRelation.density R)
    (w : ∀ d, 0≤W d) (b : ∑ d, W d=R) (z : ∀ i d, ‖Z i d‖=1) (x : G → ℝ) :
    2*(∑ i, x i*vector F Z W i) ≤ 1+size x := by
  have v := sum_le_sum (s:=univ) fun d _ =>
    component (inside f w b d) (w d) x (fun i => Z i d) (fun i => z i d)
  have m : ∑ d, mass (W d)=1 := by
    simp only [mass,← Complex.re_sum,← trace_sum,b,r.2,Complex.one_re]
  rw [← mul_sum,sum_comm,sum_add_distrib,← mul_sum,m,mul_one] at v
  simp only [vector,bias,mul_sum]
  simpa only [mul_sum] using v

theorem bound (f : directions F R) (r : GroundRelation.density R)
    (w : ∀ d, 0≤W d) (b : ∑ d, W d=R) (z : ∀ i d, ‖Z i d‖=1) :
    size (vector F Z W) ≤ 1 := by
  have t := table f r w b z (vector F Z W)
  simp only [← pow_two] at t
  change 2*size (vector F Z W)≤1+size (vector F Z W) at t
  linarith

end ClockFlow.PhaseDisk
