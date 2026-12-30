import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import ModularTime.Spectral
import Frontiers.path_capacity.extensions.EnergyClock

/-! The spectral multiplier of a translated real-line heat kernel.
Use the unnormalized Gaussian with exponent minus a times x squared. -/
namespace ModularTime.Heat
open Real Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

def G (a x : ℝ) := Real.exp (-a*x^2)
def mass (a : ℝ) := √(π/a)
def tax (a x : ℝ) := x^2 / (4*a)
def volumeFactor (a : ℝ) := (1 + √2 * mass a) * mass (2*a) / (mass a)^2

variable {a : ℝ}
theorem G_pos (a x) : 0 < G a x := exp_pos _
theorem G_sq (a x) : G a x ^ 2 = G (2*a) x := by
  rw [G,sq,← Real.exp_add,G]; ring_nf
theorem G_neg (a x) : G a (-x) = G a x := by simp [G]
theorem mass_pos (ha : 0 < a) : 0 < mass a := by unfold mass;positivity
theorem mass_sq (ha : 0 < a) : mass a ^ 2 = π/a := Real.sq_sqrt (by positivity)
theorem factor_pos (ha : 0 < a) : 0 < volumeFactor a := by unfold volumeFactor mass;positivity

theorem factor (ha : 0 < a) : volumeFactor a = 1 + √(a/(2*π)) := by
  have m : mass (2*a) = mass a/√2 := by
    unfold mass
    rw [show π/(2*a) = π/a/2 by ring,Real.sqrt_div (by positivity)]
  have n : √(a/(2*π)) = 1/(√2 * mass a) := by
    unfold mass
    rw [← Real.sqrt_mul (by norm_num),one_div,← Real.sqrt_inv]
    congr 1; field_simp
  rw [volumeFactor,m,n]
  have b := mass_pos ha
  field_simp
  ring

theorem G_int (ha : 0 < a) : Integrable (G a) := integrable_exp_neg_mul_sq ha
theorem G_mass (a) : ∫ x, G a x = mass a := integral_gaussian _
theorem G_shift (ha : 0 < a) (t : ℝ) : Integrable fun x => G a (x-t) :=
  (G_int ha).comp_sub_right _
theorem G_shift_mass (a t) : ∫ x, G a (x-t) = mass a :=
  (integral_sub_right_eq_self (G a) t).trans (G_mass a)

open PathClock

theorem wave_integrable (ha : 0 < a) (t E : ℝ) :
    Integrable fun x : ℝ => (G a (x-t):ℂ) * wave (E*x) := by
  refine (G_shift ha t).mono' (by unfold G wave;fun_prop) ?_
  filter_upwards with x
  rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (G_pos _ _)]

theorem fourier_zero (ha : 0 < a) (E : ℝ) :
    ∫ x : ℝ, (G a x:ℂ) * wave (E*x) = (mass a:ℂ) * ↑(exp (-tax a E)) := by
  have k := fourierIntegral_gaussian (b := (a:ℂ)) (by simpa using ha) (-(E:ℂ))
  have c : (mass a:ℂ) = ((π:ℂ)/a)^(1/2:ℂ) := by
    rw [mass,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [c]
  convert k using 1
  · congr 1
    funext x
    rw [G,Complex.ofReal_exp,wave]
    push_cast
    rw [mul_comm]
    congr 2
    ring
  · congr 1
    rw [Complex.ofReal_exp,tax]
    push_cast
    rw [neg_sq,neg_div]

theorem fourier (ha : 0 < a) (t E : ℝ) :
    ∫ x : ℝ, (G a (x-t):ℂ)*wave (E*x) =
      (mass a:ℂ) * ↑(exp (-tax a E)) * wave (E*t) := by
  rw [← fourier_zero ha,← integral_mul_const]
  have e := integral_sub_right_eq_self
    (fun x => (G a x:ℂ)*wave (E*x)*wave (E*t)) t (μ := volume)
  simp only [mul_assoc,← wave_add,show ∀ x : ℝ, E*(x-t)+E*t = E*x by intro x;ring] at e
  simpa only [mul_assoc,← wave_add] using e

end
end ModularTime.Heat
