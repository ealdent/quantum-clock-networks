import ClockFlow.HarmonicCost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Change of variable between the circle and the measured line. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

open Real intervalIntegral
attribute [local fun_prop] Real.continuous_arctan

def angle (y : ℝ) := π+2*arctan y

theorem angle_cos (y : ℝ) : cos (angle y) = realPart y := by
  rw [angle,cos_add,cos_pi,sin_pi,cos_two_mul,cos_arctan,div_pow,
    Real.sq_sqrt (by positivity),realPart]
  field_simp
  ring

theorem angle_sin (y : ℝ) : sin (angle y) = imagPart y := by
  rw [angle,sin_add,sin_pi,cos_pi,sin_two_mul,sin_arctan,cos_arctan,imagPart]
  have z := Real.sq_sqrt (show 0 ≤ 1+y^2 by positivity)
  field_simp
  linear_combination 2*y*z

theorem angle_lt (y : ℝ) : angle y < 2*π ∧ 0 < angle y := by
  unfold angle
  constructor <;> linarith [arctan_lt_pi_div_two y,neg_pi_div_two_lt_arctan y]

theorem measure_change {R : ℝ → ℝ} (c : Continuous R) (b : ℝ) :
    (∫ y in (-1:ℝ)..5, (R (angle (y+b)))^2 * (2/(1+(y+b)^2))) =
      ∫ z in angle (-1+b)..angle (5+b), (R z)^2 := by
  let F := fun y => ∫ z in angle (-1+b)..angle (y+b), (R z)^2
  have d (y : ℝ) :
      HasDerivAt F ((R (angle (y+b)))^2*(2/(1+(y+b)^2))) y := by
    have g : HasDerivAt (fun t => angle (t+b)) (2/(1+(y+b)^2)) y := by
      have h := (hasDerivAt_arctan (y+b)).comp y ((hasDerivAt_id' y).add_const b)
      convert (h.const_mul 2).const_add π using 1
      ring
    have j := c.pow 2
    exact (integral_hasDerivAt_right (j.intervalIntegrable _ _) (j.stronglyMeasurableAtFilter _ _)
      j.continuousAt).comp y g
  have k : Continuous fun y => (R (angle (y+b)))^2*(2/(1+(y+b)^2)) := by
    unfold angle
    fun_prop (disch := intro y; positivity)
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => d y) (k.intervalIntegrable _ _)]
  unfold F
  rw [integral_same,sub_zero]

theorem line_integral {R : ℝ → ℝ} (c : Continuous R) (h : |b| ≤ 3) :
    energy (fun y => (R (angle (y+b)))^2) ≤ 33*power 0 R := by
  have v : Continuous fun y => (R (angle (y+b)))^2 := by
    unfold angle
    fun_prop
  have u : Continuous fun y => (R (angle (y+b)))^2*(2/(1+(y+b)^2)) := by
    unfold angle
    fun_prop (disch := intro y; positivity)
  have k := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (-1:ℝ) ≤ 5) (v.intervalIntegrable _ _)
    ((continuous_const.mul u).intervalIntegrable _ _) (show ∀ y ∈ Set.Icc (-1:ℝ) 5,
      (R (angle (y+b)))^2 ≤ 33*((R (angle (y+b)))^2*(2/(1+(y+b)^2))) from by
        intro y m
        have l := clamp_abs y h
        rw [clamp_eq m] at l
        have z := pow_le_pow_left₀ (abs_nonneg _) l 2
        rw [sq_abs] at z
        have w : 1 ≤ 33*(2/(1+(y+b)^2)) := by field_simp; linarith
        linarith [mul_le_mul_of_nonneg_left w (sq_nonneg (R (angle (y+b))))])
  rw [intervalIntegral.integral_const_mul,measure_change c,integral_of_le (by norm_num : (-1:ℝ) ≤ 5)] at k
  apply k.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [power,zero_add]
  exact integral_mono_interval (angle_lt _).2.le (by
    unfold angle
    linarith [arctan_strictMono (by linarith : -1+b < 5+b)]) (angle_lt _).1.le
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((c.pow 2).intervalIntegrable _ _)

end ClockFlow.Calibration
