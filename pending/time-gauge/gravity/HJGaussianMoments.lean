import HJGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! # Unit norm and moments on the real configuration line

Integrability is established for all three moments. The first and
second moments follow by integrating the actual derivatives of the
density and of x times the density over the entire line.
-/
noncomputable section
namespace ADM.Quantum.HJ.Gaussian
open MeasureTheory
open scoped Real Topology
set_option maxHeartbeats 640000

private def rho (b x : ℝ) := Real.sqrt (b/π) * Real.exp (-b*x^2)

private theorem rho_deriv (b x : ℝ) : HasDerivAt (rho b) (-2*b*(x*rho b x)) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).const_mul (-b)).exp.const_mul (Real.sqrt (b/π))
    using 1
  rw [rho]
  norm_num
  ring

variable {b : ℝ}

private theorem mass (hb : 0 < b) : (∫ x : ℝ, rho b x) = 1 := by
  have hp := Real.pi_pos
  have e : b / π * (π / b) = 1 := by field_simp
  unfold rho
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (div_pos hb hp).le, e, Real.sqrt_one]

private theorem rho_integrable (hb : 0 < b) : Integrable (rho b) :=
  (integrable_exp_neg_mul_sq hb).const_mul (Real.sqrt (b/π))

private theorem first_integrable (hb : 0 < b) : Integrable (fun x : ℝ => x * rho b x) := by
  convert (integrable_mul_exp_neg_mul_sq hb).const_mul (Real.sqrt (b/π)) using 1
  funext x
  rw [rho]
  ring

private theorem second_integrable (hb : 0 < b) : Integrable (fun x : ℝ => x^2 * rho b x) := by
  have e := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1:ℝ) < 2)
  simp_rw [Real.rpow_two] at e
  convert e.const_mul (Real.sqrt (b/π)) using 1
  funext x
  rw [rho]
  ring

private theorem mean (hb : 0 < b) : (∫ x : ℝ, x * rho b x) = 0 := by
  have q := integral_eq_zero_of_hasDerivAt_of_integrable (rho_deriv b)
    ((first_integrable hb).const_mul (-2*b)) (rho_integrable hb)
  rw [integral_const_mul] at q
  exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (by norm_num) hb.ne')

private theorem second (hb : 0 < b) : (∫ x : ℝ, x^2 * rho b x) = 1 / (2*b) := by
  have d (x : ℝ) : HasDerivAt (fun y => y * rho b y)
      (rho b x - (2*b)*(x^2*rho b x)) x := by
    convert (hasDerivAt_id' x).mul (rho_deriv b x) using 1
    ring
  have h := (second_integrable hb).const_mul (2*b)
  have q := integral_eq_zero_of_hasDerivAt_of_integrable d
    ((rho_integrable hb).sub h) (first_integrable hb)
  rw [integral_sub (rho_integrable hb) h, integral_const_mul, mass hb] at q
  rw [eq_div_iff (by positivity : 2*b ≠ 0), mul_comm]
  exact (sub_eq_zero.mp q).symm

variable (a : ℝ → ℝ) (K : ℝ → ℂ) (t : ℝ)

theorem integrable_moments (hp : 0 < (K t).im) :
    Integrable (fun x : ℝ => ‖psi a K t x‖^2) ∧
    Integrable (fun x : ℝ => x * ‖psi a K t x‖^2) ∧
    Integrable (fun x : ℝ => x^2 * ‖psi a K t x‖^2) := by
  simp_rw [norm_sq]
  exact ⟨rho_integrable hp, first_integrable hp, second_integrable hp⟩

theorem square_integrable (hp : 0 < (K t).im) : MemLp (psi a K t) 2 volume := by
  have hc : Continuous (psi a K t) :=
    continuous_iff_continuousAt.mpr fun x => (dx a K t x).continuousAt
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (integrable_moments a K t hp).1

theorem normalized (hp : 0 < (K t).im) : (∫ x : ℝ, ‖psi a K t x‖^2) = 1 := by
  simp_rw [norm_sq]
  exact mass hp

theorem mean_zero (hp : 0 < (K t).im) : (∫ x : ℝ, x * ‖psi a K t x‖^2) = 0 := by
  simp_rw [norm_sq]
  exact mean hp

theorem moment_two (hp : 0 < (K t).im) :
    (∫ x : ℝ, x^2 * ‖psi a K t x‖^2) = 1 / (2*(K t).im) := by
  simp_rw [norm_sq]
  exact second hp

/-- The spatial derivative gives the momentum second moment in the
quadratic form of the reduced Hamiltonian. -/
theorem kinetic_moment (hp : 0 < (K t).im) :
    Integrable (fun x : ℝ => ‖deriv (psi a K t) x‖^2) ∧
    (∫ x : ℝ, ‖deriv (psi a K t) x‖^2) = ‖K t‖^2 / (2*(K t).im) := by
  have e (x : ℝ) : ‖deriv (psi a K t) x‖^2 = ‖K t‖^2 * (x^2 * ‖psi a K t x‖^2) := by
    rw [(dx a K t x).deriv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_assoc]
  simp_rw [e]
  refine ⟨(integrable_moments a K t hp).2.2.const_mul _, ?_⟩
  rw [integral_const_mul, moment_two a K t hp, mul_one_div]

#print axioms kinetic_moment
#print axioms integrable_moments
#print axioms square_integrable
#print axioms normalized
#print axioms mean_zero
#print axioms moment_two
end ADM.Quantum.HJ.Gaussian
