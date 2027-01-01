import DeSitterFlowFrame

/-! # The complete reference Gaussian covariance from HJClock

The observable is A x + B p in the original canonical variables.
Its squared norm on the actual normalized Schrödinger solution
is computed for every pair of real coefficients. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

open MeasureTheory

def observable (ψ : ℝ → ℂ) (A B x : ℝ) : ℂ :=
  A * (x:ℂ) * ψ x + B * (-Complex.I * deriv ψ x)

def moment (c k t A B : ℝ) :=
  ∫ x : ℝ, ‖observable (tensorWave c k (datum c) t) A B x‖^2

def covarianceForm (c k t A B : ℝ) :=
  ((A / size c t)^2 + (hubble c*A/k - size c t*k*B/2)^2)/k

theorem observable_norm (c k t A B x : ℝ) :
    ‖observable (tensorWave c k (datum c) t) A B x‖^2 =
      ‖(A:ℂ) + B*width c k (datum c) t‖^2 *
        (x^2 * ‖tensorWave c k (datum c) t x‖^2) := by
  have h : observable (tensorWave c k (datum c) t) A B x =
      ((A:ℂ)+B*width c k (datum c) t) * (x * tensorWave c k (datum c) t x) := by
    rw [observable,momentum_action]
    ring
  rw [h,norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable {c k : ℝ} (hc : c ≠ 0) (hk : 0 < k)
include hc hk

theorem observable_integrable (t A B : ℝ) :
    Integrable (fun x => ‖observable (tensorWave c k (datum c) t) A B x‖^2) := by
  simp_rw [observable_norm]
  exact (Gaussian.integrable_moments _ _ _ (width_pos c k _ hc hk (damped hc) t)).2.2.const_mul _

private theorem pressure (t : ℝ) :
    ‖width c k (datum c) t‖^2 * variance (tensorWave c k (datum c) t) =
      size c t^2 * k/4 := by
  let K := width c k (datum c) t
  have e : 2*(K.re^2+K.im^2) = size c t^2*k*K.im := by
    obtain ⟨a,b⟩ := parts c k t hc
    apply mul_left_cancel₀ hk.ne'
    unfold K
    linear_combination
      -(width c k (datum c) t).im * a + 2*(width c k (datum c) t).re * b
  have hi := width_pos c k _ hc hk (damped hc) t
  rw [Complex.sq_norm,Complex.normSq_apply,(born c k _ hc hk (damped hc) t).2.2.2]
  unfold K at e
  field_simp
  linarith

theorem moment_expansion (t A B : ℝ) :
    moment c k t A B = A^2*variance (tensorWave c k (datum c) t) +
      2*A*B*correlation c t k + B^2*(size c t^2*k/4) := by
  have e (w : ℂ) : ‖(A:ℂ)+B*w‖^2 = A^2+2*A*B*w.re+B^2*‖w‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [moment]
  simp_rw [observable_norm]
  rw [integral_const_mul,← variance,e,← pressure hc hk,correlation,
    mixed_value c k _ hc hk (damped hc) t,(born c k _ hc hk (damped hc) t).2.2.2]
  ring

theorem moment_value (t A B : ℝ) : moment c k t A B = covarianceForm c k t A B := by
  have h₀ := spectral_value c t k hc hk
  have h₁ := signed_value c t k hc hk
  have ha := size_pos c t
  unfold spectrum at h₀
  rw [moment_expansion hc hk,covarianceForm]
  linear_combination (norm := (field_simp; ring)) (A^2/k^3)*h₀ + (A*B/k)*h₁

theorem position_value (t : ℝ) :
    moment c k t 1 0 = variance (tensorWave c k (datum c) t) := by
  rw [moment_expansion hc hk]
  ring

theorem momentum_value (t : ℝ) : moment c k t 0 1 = size c t^2*k/4 := by
  rw [moment_expansion hc hk]
  ring

theorem mixed_moment (t : ℝ) :
    (moment c k t 1 1 - moment c k t 1 0 - moment c k t 0 1)/2 =
      correlation c t k := by
  rw [moment_expansion hc hk,moment_expansion hc hk,moment_expansion hc hk]
  ring

#print axioms observable_integrable
#print axioms moment_expansion
#print axioms moment_value
#print axioms position_value
#print axioms momentum_value
#print axioms mixed_moment

end ADM.Quantum.HJ.Flow.DeSitter
