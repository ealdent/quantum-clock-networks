import TorusFluctODELimit

/-! # The first two entries and a quantitative interval for the imaginary reading -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

variable {a T t x : ℝ}

theorem c_one : c 1 = b 0 := by
  have h : c 0 = 1 := rfl
  simpa only [show d 1 = b 0 from d_succ 0, Nat.reduceSub, h,
    Nat.cast_one, mul_one, one_mul] using (d_mul_c_pred 1).symm

theorem solution_zero_zero (a t : ℝ) :
    solution a 0 0 t = ((Real.sqrt (1 + elapsed a t ^ 2))⁻¹ : ℝ) := by
  simp [solution, c]

theorem solution_zero_one (a t : ℝ) :
    solution a 0 1 t = b 0 * w (elapsed a t) / (Real.sqrt (1 + elapsed a t ^ 2) : ℂ) := by
  simp only [solution, c_one, show c 0 = 1 by rfl, Complex.ofReal_one, one_mul,
    pow_zero, pow_one, mul_one]

theorem solution_im01 (a t : ℝ) :
    (solution a 0 1 t).im = b 0 * (elapsed a t /
      ((1 + elapsed a t ^ 2) * Real.sqrt (1 + elapsed a t ^ 2))) := by
  rw [solution_zero_one, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, add_zero, w_im, div_mul_eq_div_div, mul_div_assoc]

/-- Derivative of the reading with respect to the accumulated shear, divided by `b 0`. -/
def shapeSlope (x : ℝ) : ℝ := (1 - 2*x^2) / ((1 + x^2)^2 * Real.sqrt (1 + x^2))

theorem reading_profile_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2))) (shapeSlope x) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have hd := ((hasDerivAt_id' x).fun_pow 2).const_add 1
  apply ((hasDerivAt_id' x).div (hd.fun_mul (hd.sqrt hp.ne')) (mul_pos hp hs).ne').congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul, shapeSlope]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem deriv_solution_im01 (a t : ℝ) :
    (deriv (solution a 0 1) t).im = b 0 * (shapeSlope (elapsed a t) * lambda a t) := by
  have hd : HasDerivAt (fun u => (solution a 0 1 u).im) (deriv (solution a 0 1) t).im t := by
    rw [(solution_deriv a 0 1 t).deriv]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (solution_deriv a 0 1 t)
  apply hd.unique
  simp only [solution_im01]
  exact ((reading_profile_deriv (elapsed a t)).comp t (elapsed_deriv a t)).const_mul (b 0)

theorem shapeSlope_lower (hx : |x| ≤ 1/8) : 6/7 ≤ shapeSlope x := by
  have hx2 : x^2 ≤ 1/64 := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hq : 1 + x^2 ≤ 65/64 := by linarith
  have hs : Real.sqrt (1 + x^2) ≤ 65/64 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have hd : (1 + x^2)^2 * Real.sqrt (1 + x^2) ≤ (65/64:ℝ)^2 * (65/64:ℝ) := by
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq 2) hs (by positivity) (by positivity)
  rw [shapeSlope, le_div_iff₀ (by positivity)]
  linarith

/-- A conservative radius independent of `h`. -/
def clockRadius (a T : ℝ) : ℝ := min T (1 / (24 * (1 + |a|)))

theorem clockRadius_pos (a : ℝ) (hT : 0 < T) : 0 < clockRadius a T :=
  lt_min hT (by positivity)

theorem clockRadius_le (a T : ℝ) : clockRadius a T ≤ T := min_le_left _ _

theorem clock_bounds (ht : |t| ≤ clockRadius a T) :
    7/8 ≤ Real.exp (-(3*t)) ∧ |elapsed a t| ≤ 1/8 := by
  have h := (le_min_iff.mp ht).2
  rw [le_div_iff₀ (by positivity)] at h
  have h₁ : |t| ≤ 1/24 := by nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg a)]
  have h₂ : |a| * |t| ≤ 1/24 := by nlinarith [abs_nonneg t]
  have h₃ : |-(3*t)| = 3 * |t| := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  constructor
  · linarith [Real.add_one_le_exp (-(3*t)), le_abs_self t]
  · have he := Real.abs_exp_sub_one_le (show |-(3*t)| ≤ 1 by linarith)
    rw [h₃, abs_sub_comm] at he
    rw [elapsed, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg a)]

theorem solution_slope_lower (ht : |t| ≤ clockRadius a T) :
    3/4 * (|a| * b 0) ≤ |(deriv (solution a 0 1) t).im| := by
  obtain ⟨he, hx⟩ := clock_bounds ht
  have hs := shapeSlope_lower hx
  have hse : 3/4 ≤ shapeSlope (elapsed a t) * Real.exp (-(3*t)) := by
    have := mul_le_mul hs he (by norm_num) (by linarith)
    linarith
  rw [deriv_solution_im01, lambda, abs_mul, abs_mul, abs_mul, abs_of_pos (b_pos 0),
    abs_of_pos (by linarith : 0 < shapeSlope (elapsed a t)), abs_of_pos (Real.exp_pos _)]
  have hb := b_pos 0
  convert mul_le_mul_of_nonneg_right hse (show 0 ≤ |a| * b 0 by positivity) using 1
  ring

#print axioms solution_zero_zero
#print axioms solution_zero_one
#print axioms solution_im01
#print axioms deriv_solution_im01
#print axioms clock_bounds
#print axioms solution_slope_lower

end ADM.Quantum.Osgood.Fluct
