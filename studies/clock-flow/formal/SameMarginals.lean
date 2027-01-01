import ClockFlow.ReaderKick
import Mathlib.Data.Real.Sqrt

/-! Identical marginal constraints for a clock outcome of arbitrary
rank. Even a nonunitary instrument cannot improve the phase minimum. -/
noncomputable section
namespace ClockFlow.Reader
open Real Finset
variable {p w : ℝ}

theorem joint {a b d : ℝ}
    (row : w+a=p) (col : w+b=p) (mass : w+a+b+d=1) (pos : 0 ≤ d) :
    2*p-1 ≤ w ∧ d = w+1-2*p := by constructor <;> linarith

theorem compare (h : 1/2 < p) (l : p ≤ 1) (a : 2*p-1 ≤ w) :
    2*p-1 ≤ √(p*w) - √((1-p)*(w+1-2*p)) := by
  have hp : 0 < p := by linarith
  have hw : 0 < w := by linarith
  have k : 0 ≤ 1-p := by linarith
  have d : 0 ≤ w+1-2*p := by linarith
  let x := √(p*w)
  let y := √((1-p)*(w+1-2*p))
  have xx : x^2=p*w := sq_sqrt (by positivity)
  have yy : y^2=(1-p)*(w+1-2*p) := sq_sqrt (by positivity)
  have m : x ≤ (p+w)/2 := by nlinarith [sq_nonneg (p-w)]
  have n : y ≤ ((1-p)+(w+1-2*p))/2 := by nlinarith [sq_nonneg ((1-p)-(w+1-2*p))]
  have u : 0 < x+y := by unfold x y; positivity
  apply le_of_mul_le_mul_right _ u
  change (2*p-1)*(x+y) ≤ (x-y)*(x+y)
  have e : x+y ≤ w+1-p := by linarith
  nlinarith only [xx,yy,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*p-1 by linarith)]

variable {E : Type*} [NormedAddCommGroup E] {x y : E}

theorem same (l : p ≤ 1) (a : 2*p-1 ≤ w)
    (h : ‖x‖^2 = p*w) (k : ‖y‖^2 ≤ (1-p)*(w+1-2*p)) :
    max 0 (2*p-1) ≤ ‖x+y‖ := by
  apply max_le (norm_nonneg _)
  rcases le_or_gt p (1/2) with e|e
  · linarith [norm_nonneg (x+y)]
  have i := compare e l a
  rw [← h,sqrt_sq (norm_nonneg x)] at i
  have j := sqrt_le_sqrt k
  rw [sqrt_sq (norm_nonneg y)] at j
  have o := norm_sub_norm_le x (-y)
  rw [norm_neg,sub_neg_eq_add] at o
  linarith

theorem rest {ι : Type*} (s : Finset ι) (a : ι → ℝ) (v : ι → E)
    (ha : ∑ i ∈ s, (a i)^2 = 1-p)
    (hv : ∑ i ∈ s, ‖v i‖^2 ≤ w+1-2*p)
    (norm : ‖y‖ ≤ ∑ i ∈ s, a i * ‖v i‖) :
    ‖y‖^2 ≤ (1-p)*(w+1-2*p) := by
  have t := sum_mul_sq_le_sq_mul_sq s a (fun i => ‖v i‖)
  rw [ha] at t
  have r : 0 ≤ 1-p := ha ▸ sum_nonneg (fun i _ => sq_nonneg (a i))
  exact ((pow_le_pow_left₀ (norm_nonneg _) norm 2).trans t).trans
    (mul_le_mul_of_nonneg_left hv r)

end ClockFlow.Reader
