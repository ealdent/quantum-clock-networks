import TensorDerivative

/-! # Uniform integrable bounds for quadratic and quartic Gaussian jets -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG Set MeasureTheory Filter
open scoped Real Topology
set_option maxHeartbeats 980000

theorem power_integrable {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^n * Real.exp (-b*x^2)) := by
  have hn : (-1:ℝ) < (n:ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb hn

theorem tri_bound (A B C : ℂ) (x : ℝ) :
    ‖A + B*(x:ℂ)^2 + C*(x:ℂ)^4‖^2 ≤
      4 * (‖A‖^2 + ‖B‖^2*x^4 + ‖C‖^2*x^8) := by
  have h := (norm_add_le (A + B*(x:ℂ)^2) (C*(x:ℂ)^4)).trans
    (add_le_add_right (norm_add_le A (B*(x:ℂ)^2)) ‖C*(x:ℂ)^4‖)
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs,pow_mul],
    sq_abs] at e
  refine e.trans ?_
  linear_combination
    2 * sq_nonneg (‖A‖ - ‖B‖*x^2) + sq_nonneg (‖A‖ + ‖B‖*x^2 - ‖C‖*x^4) +
    2 * sq_nonneg (‖C‖*x^4)

def major (a b c m : ℝ) (x : ℝ) :=
  4 * (a * (x^0 * Real.exp (-m*x^2)) +
    b * (x^4 * Real.exp (-m*x^2)) + c * (x^8 * Real.exp (-m*x^2)))

theorem major_integrable (a b c : ℝ) {m : ℝ} (hm : 0 < m) :
    Integrable (major a b c m) :=
  ((((power_integrable hm 0).const_mul a).add ((power_integrable hm 4).const_mul b)).add
    ((power_integrable hm 8).const_mul c)).const_mul 4

theorem major_bound {A B C z : ℂ} {a b c m h x : ℝ} (hm : m ≤ h)
    (ha : ‖A‖^2*√(h/π) ≤ a) (hb : ‖B‖^2*√(h/π) ≤ b) (hc : ‖C‖^2*√(h/π) ≤ c)
    (hz : ‖z‖^2 = √(h/π) * Real.exp (-h*x^2)) :
    ‖(A+B*(x:ℂ)^2+C*(x:ℂ)^4)*z‖^2 ≤ major a b c m x := by
  rw [norm_mul,mul_pow,hz]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hm) (sq_nonneg x))
  calc
    _ ≤ 4 * (‖A‖^2 + ‖B‖^2*x^4 + ‖C‖^2*x^8) * (√(h/π)*Real.exp (-m*x^2)) := by
      gcongr
      exact tri_bound A B C x
    _ = major (‖A‖^2*√(h/π)) (‖B‖^2*√(h/π)) (‖C‖^2*√(h/π)) m x := by
      unfold major
      ring
    _ ≤ _ := by unfold major; gcongr

#print axioms power_integrable
#print axioms tri_bound
#print axioms major_integrable
#print axioms major_bound
end ADM.Cone.Volume.WKB
