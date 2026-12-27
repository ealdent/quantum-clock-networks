import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The Gaussian centered on two points a unit apart is largest
at the midpoint. Quantify the loss when their distance increases. -/
namespace ClockStationary
open Real Finset
noncomputable section

def G (x : ℝ) := exp (-2*x^2)
def peak := 2 * exp (-(1/2))

theorem positive (x : ℝ) : 0 < G x := exp_pos _

theorem radial (x : ℝ) : G |x| = G x := by rw [G,G,sq_abs]

theorem down {u v : ℝ} (h : 0 ≤ u) (p : u ≤ v) : G v ≤ G u := by
  unfold G
  rw [exp_le_exp]
  nlinarith

theorem split {x y : ℝ} (h : x+y = 1) : G x + G y ≤ peak := by
  let t := x-y
  have a : -2*x^2 = -(1/2)-t^2/2 + -t := by dsimp [t]; nlinarith [congrArg (· ^2) h]
  have b : -2*y^2 = -(1/2)-t^2/2 + t := by dsimp [t]; nlinarith [congrArg (· ^2) h]
  rw [G,G,a,b,exp_add,exp_add,← mul_add]
  calc
    _ ≤ exp (-(1/2)-t^2/2) * (2 * exp (t^2/2)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have m := cosh_le_exp_half_sq t
      rw [cosh_eq] at m
      linarith
    _ = peak := by rw [mul_left_comm,← exp_add,sub_add_cancel,peak]

theorem exp_high : exp 2 < 8 := by
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [exp_one_lt_d9,exp_pos 1]

theorem exp_low : exp (1/2) < 2 := by
  have e : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
  nlinarith [exp_one_lt_d9]

theorem alone (x : ℝ) : G x < peak := by
  have m : (1:ℝ) < peak := by
    rw [peak,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _),one_mul]
    exact exp_low
  exact lt_of_le_of_lt (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x] : -2*x^2 ≤ 0)) m

theorem envelope {t : ℝ} (lo : 1/2 ≤ t) (hi : t ≤ 2) : exp t ≤ 4*t := by
  let x := (2-t)*2/3
  have a : 0 ≤ x := by dsimp [x];linarith
  have b : 0 ≤ 1-x := by dsimp [x];linarith
  have h := convexOn_exp.2 (Set.mem_univ (1/2)) (Set.mem_univ 2) a b (by ring)
  simp only [smul_eq_mul] at h
  have p : x*(1/2)+(1-x)*2 = t := by unfold x;ring
  rw [p] at h
  linarith only [h,p,mul_le_mul_of_nonneg_left exp_low.le a,
    mul_le_mul_of_nonneg_left exp_high.le b]

theorem weight {v : ℝ} (lo : 1/2 ≤ v) (hi : v ≤ 1) : 1/2 ≤ 4*v^2 * G v := by
  have p := envelope (t := 2*v^2) (by nlinarith) (by nlinarith)
  rw [G,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith

end
end ClockStationary
