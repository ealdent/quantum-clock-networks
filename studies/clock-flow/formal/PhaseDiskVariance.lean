import ClockFlow.PhaseDiskSquare
import ClockFlow.PhaseDiskBias

/-! A separate variance inequality for every hidden component, including a zero component. -/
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

def scaled (x : G → ℝ) (a : G → ℂ) (i : G) := x i*(a i).re

omit [DecidableEq I] in
theorem linear (F : G → Operator I) (R : Operator I) (x : G → ℝ) :
    dot R (form F x)=∑ i, x i*dot R (F i) := by
  rw [dot_symm,form,← dot_sum]
  exact sum_congr rfl fun i _ => by rw [dot_scale,dot_symm]

theorem radial (f : directions F R) (x : G → ℝ) :
    dot R (form F x*form F x)=size x*mass R := by
  rw [dot_symm,dot,square f,trace_smul,Complex.smul_re,smul_eq_mul,mass]

theorem shorter (x : G → ℝ) (a : G → ℂ) (h : ∀ i, ‖a i‖=1) : size (scaled x a) ≤ size x := by
  refine sum_le_sum fun i _ => ?_
  have k : |(a i).re|≤1 := (Complex.abs_re_le_norm (a i)).trans_eq (h i)
  rw [scaled,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_abs (a i).re,abs_nonneg (a i).re])

theorem component (f : directions F R) (r : 0≤R)
    (x : G → ℝ) (a : G → ℂ) (h : ∀ i, ‖a i‖=1) :
    2*(∑ i, x i*((a i).re * dot R (F i))) ≤ mass R + size x*mass R := by
  have v := Answer.dot_square r (herm f (scaled x a))
  rw [dot_max,radial f,linear] at v
  simp only [scaled,mul_assoc] at v
  have m : 0 ≤ mass R := (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp r).trace_nonneg).1
  linarith only [v,mul_le_mul_of_nonneg_right (shorter x a h) m]

end ClockFlow.PhaseDisk
