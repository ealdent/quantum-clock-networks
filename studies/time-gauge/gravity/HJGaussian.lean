import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Gaussian wave of one real tensor oscillator

The normalization is the positive fourth root. The real phase integral
has lower endpoint zero, which fixes a constant phase convention.
-/
noncomputable section
namespace ADM.Quantum.HJ.Gaussian
open MeasureTheory
open scoped Real Topology
set_option maxHeartbeats 640000

def rhs (a k : ℝ) (K : ℂ) : ℂ :=
  -2 * ((a:ℂ)^3)⁻¹ * K^2 - (a:ℂ) * (k:ℂ)^2 / 2

def amplitude (b : ℝ) : ℝ := Real.sqrt (Real.sqrt (b / π))

def phase (a : ℝ → ℝ) (K : ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, (K s).im / (a s)^3

def exponent (a : ℝ → ℝ) (K : ℝ → ℂ) (t x : ℝ) : ℂ :=
  Complex.I * (K t * (x:ℂ)^2 / 2 - phase a K t)

def psi (a : ℝ → ℝ) (K : ℝ → ℂ) (t x : ℝ) : ℂ :=
  amplitude (K t).im * Complex.exp (exponent a K t x)

variable (a : ℝ → ℝ) (K : ℝ → ℂ) (t x : ℝ)

theorem amplitude_sq (b : ℝ) : (amplitude b)^2 = Real.sqrt (b/π) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem phase_zero : phase a K 0 = 0 := intervalIntegral.integral_same

theorem norm_sq : ‖psi a K t x‖^2 =
    Real.sqrt ((K t).im / π) * Real.exp (-(K t).im * x^2) := by
  have e : (exponent a K t x).re = -(K t).im * x^2 / 2 := by
    unfold exponent
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, Complex.ofReal_im, sub_zero, ← Complex.ofReal_pow]
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [psi, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, amplitude_sq,
    Complex.norm_exp, e, sq (Real.exp _), ← Real.exp_add, add_halves]

private theorem dx_exponent : HasDerivAt (exponent a K t) (Complex.I * K t * x) x := by
  have h : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  convert (((((h.fun_pow 2).const_mul (K t)).div_const 2).sub_const
    (phase a K t : ℂ)).const_mul Complex.I) using 1
  norm_num
  ring

theorem dx : HasDerivAt (psi a K t) (Complex.I * K t * x * psi a K t x) x := by
  convert (dx_exponent a K t x).cexp.const_mul (amplitude (K t).im : ℂ) using 1
  rw [psi]
  ring

theorem dxx : HasDerivAt (deriv (psi a K t))
    ((Complex.I * K t - (K t)^2 * (x:ℂ)^2) * psi a K t x) x := by
  have h : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
  have e : deriv (psi a K t) = fun u => Complex.I * K t * u * psi a K t u :=
    funext fun u => (dx a K t u).deriv
  rw [e]
  convert (h.const_mul (Complex.I * K t)).mul (dx a K t x) using 1
  linear_combination -((K t)^2 * (x:ℂ)^2 * psi a K t x) * Complex.I_sq

#print axioms amplitude_sq
#print axioms norm_sq
#print axioms dx
#print axioms dxx
end ADM.Quantum.HJ.Gaussian
