import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Three successive angular errors of less than thirty degrees
cannot turn one sharp reading into an orthogonal reading. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem first_bound {w b z : E}
    (hw : ‖w‖=1) (hb : ‖b‖=1) (hz : ‖z‖=1)
    (p : √3/2 < inner ℝ w b) (q : √3/2 < inner ℝ b z) :
    1/2 < inner ℝ w z := by
  have h := sq_nonneg ‖w+z-√3 • b‖
  rw [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,inner_add_left,real_inner_comm b z,hw,hz,hb] at h
  have t : 0 < √3 := by positivity
  linarith only [h,mul_lt_mul_of_pos_left p t,mul_lt_mul_of_pos_left q t,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem three_links {w b z r : E}
    (hw : ‖w‖=1) (hb : ‖b‖=1) (hz : ‖z‖=1) (hr : ‖r‖=1)
    (p : √3/2 < inner ℝ w b) (q : √3/2 < inner ℝ b z)
    (u : √3/2 < inner ℝ w r) : inner ℝ z r ≠ 0 := by
  intro v
  have a := first_bound hw hb hz p q
  have h := sq_nonneg ‖(2:ℝ) • w-z-√3 • r‖
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left,
    real_inner_smul_left,v,hw,hz,hr] at h
  have t : 0 < √3 := by positivity
  linarith only [a,h,mul_lt_mul_of_pos_left u t,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem distinct {w y z : E} (hw : ‖w‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (p : √2/2 < inner ℝ w y) (q : √2/2 < inner ℝ w z) :
    inner ℝ y z ≠ 0 := by
  intro v
  have h := sq_nonneg ‖√2 • w - (y+z)‖
  rw [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,inner_add_right,v,hw,hy,hz] at h
  have t : 0 < √2 := by positivity
  linarith only [h,mul_lt_mul_of_pos_left p t,mul_lt_mul_of_pos_left q t,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end ClockFlow.SharpPrediction
