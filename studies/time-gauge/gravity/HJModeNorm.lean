import HJModeTime
import HJGaussianMoments

/-! # Actual Born moments, including the signed symmetrized covariance

The momentum acts as -i times the derivative in the tensor coordinate.
We integrate the real part of x times its matrix element. Only the
single-oscillator quantization and the positive width enter here.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open MeasureTheory Riccati
open scoped Real
set_option maxHeartbeats 940000

def variance (ψ : ℝ → ℂ) := ∫ x : ℝ, x^2 * ‖ψ x‖^2

def mixed (ψ : ℝ → ℂ) :=
  ∫ x : ℝ, x * (star (ψ x) * (-Complex.I * deriv ψ x)).re

variable (c k : ℝ) (d : ℂ) (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (t : ℝ)

theorem momentum_action (x : ℝ) :
    -Complex.I * deriv (tensorWave c k d t) x =
      width c k d t * (x:ℂ) * tensorWave c k d t x := by
  rw [tensorWave, (Gaussian.dx _ _ _ _).deriv, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul]

include hc hk hd

theorem born :
    MemLp (tensorWave c k d t) 2 MeasureTheory.volume ∧
    (∫ x : ℝ, ‖tensorWave c k d t x‖^2) = 1 ∧
    (∫ x : ℝ, x * ‖tensorWave c k d t x‖^2) = 0 ∧
    variance (tensorWave c k d t) = 1/(2*(width c k d t).im) := by
  have hp := width_pos c k d hc hk hd t
  exact ⟨Gaussian.square_integrable _ _ _ hp, Gaussian.normalized _ _ _ hp,
    Gaussian.mean_zero _ _ _ hp, Gaussian.moment_two _ _ _ hp⟩

theorem mixed_value :
    mixed (tensorWave c k d t) = (width c k d t).re / (2*(width c k d t).im) := by
  have e (x : ℝ) :
      x * (star (tensorWave c k d t x) *
        (-Complex.I * deriv (tensorWave c k d t) x)).re =
      (width c k d t).re * (x^2 * ‖tensorWave c k d t x‖^2) := by
    rw [momentum_action, mul_left_comm, mul_comm (star _), Complex.star_def,
      Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
    ring
  rw [mixed]
  simp_rw [e]
  rw [integral_const_mul, ← variance, (born c k d hc hk hd t).2.2.2]
  ring

#print axioms momentum_action
#print axioms born
#print axioms mixed_value
end ADM.Quantum.HJ.Flow
