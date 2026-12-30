import ChernHelicityPath
import ChernHelicityLog
import ChernPolynomialSection

/-! # Helicity obstruction for the gravitational Chern–Simons boundary factor

These statements concern the representatives of the leading boundary data
alone. No finite-volume corrections or other wave factors are included. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

/-- Real logarithm of the modulus of the actual polynomial representative
evaluated along the metric line. -/
def logAmplitude (P : Polynomial ℂ) (v : Fields J) (t : ℝ) : ℝ :=
  Real.log ‖(liftPolynomial P).val.val (region.move (flat 0) v t)‖

theorem logAmplitude_eval (P : Polynomial ℂ) (v : Fields J) (t : ℝ) :
    logAmplitude P v t = Real.log ‖P.eval (theta v t:ℂ)‖ := by
  rw [logAmplitude,lift_eval,theta,ofLabel_eval]

variable {P : Polynomial ℂ} (hp : P.eval 0 ≠ 0)

include hp

theorem amplitude_nonzero (v : Fields J) :
    ∀ᶠ t in 𝓝 (0:ℝ), P.eval (theta v t:ℂ) ≠ 0 := by
  have hc := (P.continuous.continuousAt.comp
    (theta_deriv v).self_of_nhds.ofReal_comp.continuousAt)
  apply hc.eventually_ne
  simpa only [Function.comp_apply,theta_zero,Complex.ofReal_zero] using hp

theorem amplitude_first (v : Fields J) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (logAmplitude P v)
      (logSlope P (theta v t) * slope v t) t := by
  filter_upwards [theta_deriv v, amplitude_nonzero hp v] with t ht hn
  have h := (polynomial_log P (theta v t) hn).comp t ht
  have he : logAmplitude P v = (fun x : ℝ => Real.log ‖P.eval (x:ℂ)‖) ∘ theta v :=
    funext (logAmplitude_eval P v)
  rw [he]
  exact h

theorem amplitude_critical (v : Fields J) : HasDerivAt (logAmplitude P v) 0 0 := by
  simpa only [slope_zero,mul_zero] using (amplitude_first hp v).self_of_nhds

private theorem rate_deriv (v : Fields J) :
    HasDerivAt (fun t => logSlope P (theta v t) * slope v t)
      (logSlope P 0 * hessian v) 0 := by
  have hn : P.eval (theta v 0:ℂ) ≠ 0 := (amplitude_nonzero hp v).self_of_nhds
  have hf := (logSlope_diff P (theta v 0) hn).hasDerivAt.comp 0
    (theta_deriv v).self_of_nhds
  have e := hf.mul (slope_deriv v)
  simpa only [Function.comp_apply,slope_zero,mul_zero,zero_add,theta_zero] using e

theorem amplitude_second (v : Fields J) :
    HasDerivAt (deriv (logAmplitude P v)) (logSlope P 0 * hessian v) 0 := by
  apply (rate_deriv hp v).congr_of_eventuallyEq
  exact (amplitude_first hp v).mono fun _ ht => ht.deriv

theorem amplitude_limit (v : Fields J) :
    Tendsto (fun t => (logAmplitude P v t - logAmplitude P v 0) / t^2) (𝓝[≠] 0)
      (𝓝 (logSlope P 0 * hessian v / 2)) := by
  refine quadratic_limit ?_ (rate_deriv hp v) (sub_self _) ?_
  · exact (amplitude_first hp v).mono fun _ ht => ht.sub_const _
  · rw [slope_zero,mul_zero]

theorem circular_log_limit (k : ℕ) (e : ℝ) :
    Tendsto (fun t => (logAmplitude P (circular k e) t -
      logAmplitude P (circular k e) 0) / t^2) (𝓝[≠] 0)
      (𝓝 (logSlope P 0 * (k:ℝ)^3 * e)) := by
  have h := amplitude_limit hp (circular k e)
  rwa [hessian_circular, show logSlope P 0 * (2 * (k:ℝ)^3 * e) / 2 =
    logSlope P 0 * (k:ℝ)^3 * e by ring] at h

theorem no_joint_decay (k : ℕ) :
    ¬ (deriv (deriv (logAmplitude P (circular k 1))) 0 < 0 ∧
       deriv (deriv (logAmplitude P (circular k (-1)))) 0 < 0) := by
  rw [(amplitude_second hp _).deriv,(amplitude_second hp _).deriv,
    hessian_circular,hessian_circular,mul_one,mul_neg_one,mul_neg]
  intro h
  exact (not_lt_of_ge h.1.le) (neg_lt_zero.mp h.2)

theorem sine_log_zero (k : ℕ) (a b : ℝ) :
    deriv (deriv (logAmplitude P (polarizedMode k a b))) 0 = 0 := by
  rw [(amplitude_second hp _).deriv,hessian_sine,mul_zero]

#print axioms amplitude_second
#print axioms circular_log_limit
#print axioms no_joint_decay
#print axioms sine_log_zero
end ADM.Quantum.Chern.Helicity
