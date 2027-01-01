import ClockFlow.PhaseDiskDecision

/-! The best average and worst-coordinate error coincide, at a constant vector. -/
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

def threshold (G : Type*) [Fintype G] : ℝ :=
  (1-(Real.sqrt (Fintype.card G))⁻¹)/2

theorem radial_bound {x : G → ℝ} (d : size x ≤ 1) :
    ∑ i, x i ≤ Real.sqrt (Fintype.card G) := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
  have b : (∑ i, x i)^2 ≤ (Fintype.card G:ℝ) :=
    a.trans (mul_le_of_le_one_right (by positivity) d)
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt b)

theorem mean [Nonempty G] {e : G → ℝ} (d : size (contrast e)≤1) :
    Fintype.card G * threshold G ≤ ∑ i, e i := by
  have t := radial_bound d
  simp only [contrast,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum] at t
  have z : (0:ℝ)<Fintype.card G := by positivity
  have h : (Fintype.card G:ℝ)*(Real.sqrt (Fintype.card G))⁻¹=Real.sqrt (Fintype.card G) := by
    rw [← div_eq_mul_inv,div_eq_iff (by positivity),← pow_two,Real.sq_sqrt z.le]
  unfold threshold
  linarith

theorem worst [Nonempty G] {e : G → ℝ} (d : size (contrast e)≤1) :
    ∃ i, threshold G ≤ e i := by
  by_contra! h
  have t := sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
  simp only [sum_const,card_univ,nsmul_eq_mul] at t
  exact (mean d).not_gt t

theorem boundary (G : Type*) [Fintype G] [Nonempty G] :
    size (contrast (fun _ : G => threshold G))=1 := by
  have t : 1-2*threshold G=(Real.sqrt (Fintype.card G))⁻¹ := by rw [threshold]; ring
  simp only [size,contrast,t,sum_const,card_univ,nsmul_eq_mul,inv_pow,Real.sq_sqrt (by positivity :
    (0:ℝ)≤Fintype.card G)]
  exact mul_inv_cancel₀ (by positivity)

end ClockFlow.PhaseDisk
