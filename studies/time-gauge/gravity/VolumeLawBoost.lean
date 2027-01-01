import PeriodicSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Finite first-circle boosts in angular coordinates
The real lift commutes with addition of 2π. Its inverse is given by
the negative parameter, even as a real lift rather than only modulo 2π.
-/

noncomputable section
namespace ADM.VolumeLaw
open Real Set
open scoped ContDiff
set_option maxHeartbeats 1150000

def den (u c : ℝ) := 1 + u^2 + 2*u*c

def tilt (u x : ℝ) := u*sin x / (1+u*cos x)

def boost (u x : ℝ) := x - 2*arctan (tilt u x)

theorem lower_pos {u : ℝ} (hu : |u| < 1) (x : ℝ) : 0 < 1+u*cos x := by
  have h : |u*cos x| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans_lt hu
  linarith [(abs_lt.mp h).1]

theorem den_eq (u x : ℝ) : den u (cos x) = (1+u*cos x)^2 + (u*sin x)^2 := by
  unfold den
  linear_combination -u^2 * sin_sq_add_cos_sq x

theorem den_pos {u : ℝ} (hu : |u| < 1) (x : ℝ) : 0 < den u (cos x) := by
  rw [den_eq]
  exact add_pos_of_pos_of_nonneg (pow_pos (lower_pos hu _) _) (sq_nonneg _)

private theorem twice_atan (r : ℝ) :
    cos (2*arctan r) = (1-r^2)/(1+r^2) ∧ sin (2*arctan r) = 2*r/(1+r^2) := by
  have h : 0 < 1+r^2 := by positivity
  have e := Real.sq_sqrt h.le
  rw [two_mul,cos_add,sin_add,sin_arctan,cos_arctan]
  have k := Real.sqrt_pos.mpr h
  constructor <;> field_simp <;> rw [e]
  ring

private theorem twice_div (a b : ℝ) (hb : b ≠ 0) :
    cos (2*arctan (a/b)) = (b^2-a^2)/(b^2+a^2) ∧
    sin (2*arctan (a/b)) = 2*a*b/(b^2+a^2) := by
  have h : 1+(a/b)^2 ≠ 0 := by positivity
  have k : b^2+a^2 ≠ 0 := by positivity
  rw [(twice_atan _).1,(twice_atan _).2,div_eq_div_iff h k,div_eq_div_iff h k]
  constructor
  · rw [div_pow]
    field_simp
  · rw [div_pow]
    field_simp

theorem boost_cos {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    cos (boost u x) = ((1+u^2)*cos x+2*u) / den u (cos x) := by
  have ha := (lower_pos hu x).ne'
  have hb := (den_pos hu x).ne'
  rw [boost,cos_sub,tilt,(twice_div _ _ ha).1,(twice_div _ _ ha).2,← den_eq]
  field_simp
  linear_combination (2*u + u^2*cos x) * sin_sq_add_cos_sq x

theorem boost_sin {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    sin (boost u x) = (1-u^2)*sin x / den u (cos x) := by
  have ha := (lower_pos hu x).ne'
  have hb := (den_pos hu x).ne'
  rw [boost,sin_sub,tilt,(twice_div _ _ ha).1,(twice_div _ _ ha).2,← den_eq]
  field_simp
  linear_combination -(u^2*sin x) * sin_sq_add_cos_sq x

theorem boost_inverse {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    boost (-u) (boost u x) = x := by
  have k : tilt (-u) (boost u x) = -tilt u x := by
    have h : |-u| < 1 := by rwa [abs_neg]
    have ha := (lower_pos hu x).ne'
    have hb := (den_pos hu x).ne'
    rw [tilt,tilt,div_eq_iff (lower_pos h (boost u x)).ne',boost_sin hu,boost_cos hu]
    field_simp
    unfold den
    ring
  rw [boost,k,arctan_neg,boost]
  ring

theorem boost_period (u x : ℝ) : boost u (x+2*π) = boost u x + 2*π := by
  simp only [boost,tilt,sin_add_two_pi,cos_add_two_pi]
  ring

theorem boost_zero (x : ℝ) : boost 0 x = x := by simp [boost,tilt]

theorem boost_smooth {u : ℝ} (hu : |u| < 1) : ContDiff ℝ ∞ (boost u) := by
  have ht : ContDiff ℝ ∞ (tilt u) :=
    (contDiff_const.mul contDiff_sin).div
      (contDiff_const.add (contDiff_const.mul contDiff_cos)) fun x => (lower_pos hu x).ne'
  exact contDiff_id.sub (contDiff_const.mul (contDiff_arctan.comp ht))

theorem boost_deriv {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    HasDerivAt (boost u) ((1-u^2) / den u (cos x)) x := by
  have ha := (lower_pos hu x).ne'
  have hb := (den_pos hu x).ne'
  have ht : HasDerivAt (tilt u) ((u*cos x + u^2)/(1+u*cos x)^2) x := by
    have k := ((hasDerivAt_sin x).const_mul u).div
      (((hasDerivAt_cos x).const_mul u).const_add 1) ha
    convert k using 1
    congr 1
    linear_combination -u^2 * sin_sq_add_cos_sq x
  have hd : 1+(tilt u x)^2 = den u (cos x)/(1+u*cos x)^2 := by
    rw [den_eq,tilt]
    field_simp
  convert (hasDerivAt_id' x).sub (ht.arctan.const_mul 2) using 1
  rw [hd]
  field_simp
  unfold den
  ring

theorem boost_deriv_pos {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    0 < (1-u^2) / den u (cos x) :=
  div_pos (sub_pos.mpr (by nlinarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2])) (den_pos hu x)

#print axioms boost_deriv
#print axioms boost_cos
#print axioms boost_sin
#print axioms boost_inverse
#print axioms boost_smooth
end ADM.VolumeLaw
