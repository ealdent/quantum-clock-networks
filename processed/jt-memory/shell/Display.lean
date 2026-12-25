import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open Real
namespace RingDisplay

/-- A homogeneous massless angular field on a circular worldsheet. -/
theorem legendre (r i u p : ℝ) (hr : 0 < r) (hi : 0 < i) (hp : p = i*r*u) :
    p*u - i*r*u^2/2 = (p^2/(2*i))/r ∧ u = p/(i*r) := by
  rw [hp]
  constructor <;> field_simp; ring

/-- The two memory levels are (1,2), (2,1). The coefficients are the
    inverse inertias in gravitational units. Total shift charge stays 3. -/
theorem rotorPair (l h : ℝ) (hl : 0 < l) (gap : l < h) (sm : h < 4*l) :
    let a := (4*h-l)/15
    let b := (4*l-h)/15
    0 < a ∧ 0 < b ∧ a+4*b=l ∧ 4*a+b=h := by
  dsimp
  exact ⟨by linarith,by linarith,by ring,by ring⟩

/-- The two diagonal integrals coincide. This checks the off-diagonal
    Fourier coefficient of the positive semicircle for relative angle. -/
theorem semicircle :
    (∫ _u in -(π/2)..π/2, (1:ℝ))/(2*π) = 1/2 ∧
    (∫ u in -(π/2)..π/2, cos u)/(2*π) = 1/π ∧
    (∫ u in -(π/2)..π/2, sin u)/(2*π) = 0 := by
  have integral_cos := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => Real.hasDerivAt_sin u)
    (Real.continuous_cos.intervalIntegrable (-(π/2)) (π/2))
  have integral_sin : (∫ u in -(π/2)..π/2, sin u) = -cos (π/2) - -cos (-(π/2)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => -cos x)
    · intro x _
      simpa using (Real.hasDerivAt_cos x).neg
    · exact Real.continuous_sin.intervalIntegrable _ _
  rw [intervalIntegral.integral_const, smul_eq_mul, integral_cos, integral_sin,
    sin_neg, sin_pi_div_two, cos_neg]
  have hp := pi_pos
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · ring

theorem quadrature (x y c : ℝ) :
    ((1/2+c*(cos x-cos y)/(2*π))+1/2)/2 =
      1/2+(2/π)*(c/8)*(cos x-cos y) := by ring

/-- W(j,u) is strictly decreasing at fixed inverse radius whenever the
    normal is positive. This algebraic difference avoids derivatives. -/
def W (d B j u : ℝ) := d^2/(4*j^2) - 1 + B*u^2 + j^2/4*u^4

theorem separating (d B j k u : ℝ) (hj : 0 < j) (h : j < k)
    (norm : k^2*u^2 < d) : W d B k u < W d B j u := by
  have h0 : 0 < k := by linarith
  have hk : j*k ≤ k^2 := by nlinarith
  have h1 : j*k*u^2 < d := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg u)]
  have h2 : (j*k*u^2)^2 < d^2 := by
    have n : 0 ≤ j*k*u^2 := by positivity
    nlinarith
  have h3 : 0 < (k^2-j^2)*(d^2-(j*k*u^2)^2) :=
    mul_pos (by nlinarith) (by linarith)
  unfold W
  field_simp
  linarith

/-- Horizon-regular rapidity variation. For positive speed v define
    P = log(l+v)-log(w+v). The differentiated normal equations and
    the stress jump determine its j derivative without a time gauge. -/
theorem regular (r l w v dl dw dv : ℝ) (hr : 0 < r) (hv : 0 < v)
    (pl : 0 < l+v) (pw : 0 < w+v)
    (hl : l*dl = v*dv) (hw : w*dw = v*dv)
    (jump : r*(dl-dw) = 1) :
    (dl+dv)/(l+v) - (dw+dv)/(w+v) = 1/(r*v) := by
  have f : (dl+dv)/(l+v) = dl/v := by
    rw [div_eq_div_iff pl.ne' hv.ne']
    linarith
  have g : (dw+dv)/(w+v) = dw/v := by
    rw [div_eq_div_iff pw.ne' hv.ne']
    linarith
  rw [f,g]
  field_simp
  linarith

/-- Quartic integral for the reflected branch after t = R/r.
    R is the larger root radius and S the smaller one. -/
theorem quartic (R S A t : ℝ) (h : 0 < t) :
    A*((R/t)^2-R^2)*((R/t)^2-S^2)*t^4 =
    A*R^2*(1-t^2)*(R^2-S^2*t^2) := by
  field_simp

/-- Landen angle change. c,s stand for squared cosine and sine. -/
theorem landen (x y c s : ℝ) (h : c+s=1) :
    (x*c-y*s)^2 + (x+y)^2*c*s = x^2*c+y^2*s ∧
    (x*c-y*s)^2 + 4*x*y*c*s = (x*c+y*s)^2 ∧
    (x^2*c+y^2*s) + x*y = (x+y)*(x*c+y*s) := by
  exact ⟨by linear_combination (x^2*c+y^2*s)*h,by ring,by linear_combination -x*y*h⟩

#print axioms legendre
#print axioms rotorPair
#print axioms semicircle
#print axioms quadrature
#print axioms separating
#print axioms regular
#print axioms quartic
#print axioms landen
end RingDisplay
