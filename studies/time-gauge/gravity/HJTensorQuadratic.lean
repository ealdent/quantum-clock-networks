import HJTensorKinetic

/-!
# The classical transverse tensor quadratic form

All contractions use the integral on the three-torus. The frequency
normalization uses both off-diagonal slots of the cross polarization.
The spatial gauge test is made at the rescaled background itself.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (s : ℝ) (k : ℕ) (b d : ℝ)

theorem scaledOrigin_critical :
    momentumAt (rescale s background) (curvature 1) = 0 :=
  zero_stays s background (scale_curvature 1) curvature_stationary

theorem scaledOrigin_tangent (X : Vec R) :
    (tangent X).X (rescale s background) = stretch s ((tangent X).X background) := by
  rw [tangent_X, tangent_X, Symbol.v, Symbol.v, scaledOrigin_q,
    Symbol.lie_scale, dir_const, zero_smul, zero_add]
  funext j
  rcases j with _ | ⟨i,j⟩
  · rfl
  · exact (Algebra.smul_def (Real.exp s) (lie chart X delta i j)).symm

theorem tensorDual_shift (X : Vec R) :
    pairing (tensorDual s k b d) ((tangent X).X (rescale s background)) = 0 := by
  rw [scaledOrigin_tangent, tensorDual_pair, background, polarizedMode_shift]
  rw [tangent_X]
  change chart.dir X 0 = 0
  simp [Electric.Chart.dir]

theorem tensorDual_dilation :
    pairing (tensorDual s k b d) (metricDilation.X (rescale s background)) = 0 := by
  rw [dilation_X, scaledOrigin_q, tensorDual, map_smul pairing,
    LinearMap.smul_apply, polarizedMode_trace_pairing, smul_zero]

/-- Mixed versions retain all frequencies and both real polarizations. -/
theorem tensor_kinetic_mixed (l : ℕ) (f h : ℝ) :
    pairing (tensorDual s k b d)
      ((kernel 1).A (rescale s background) (tensorDual s l f h)) =
    ((Real.exp (s/2))^3)⁻¹ * pairing (polarizedMode k b d) (polarizedMode l f h) := by
  rw [tensorDual_push, map_smul, tensorDual_pair s k b d _ rfl, smul_eq_mul]

theorem tensor_hessian_mixed (v : Fields J) :
    pairing (hessianAt (rescale s background) (curvature 1)
        (stretch s (polarizedMode k b d))) (stretch s v) =
      Real.exp (s/2) * ((k : ℝ)^2/2) * pairing (polarizedMode k b d) v := by
  have e : hessianAt background (curvature 1) (polarizedMode k b d) =
      ((k:ℝ)^2/2) • polarizedMode k b d := by
    rw [curvature, hessianAt_label]
    exact U_hess_polarized k b d
  have h := finite_hessian s background (scale_curvature 1) (polarizedMode k b d) v
  rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, one_div, inv_mul_eq_div] at h
  exact h

theorem tensor_potential (hk : 0 < k) (hu : b^2+d^2 = 1) :
    pairing (hessianAt (rescale s background) (curvature 1)
      (stretch s (polarizedMode k b d))) (stretch s (polarizedMode k b d)) / 2 =
        Real.exp (s/2) * (k:ℝ)^2 / 4 := by
  rw [tensor_hessian_mixed, polarizedMode_pairing hk, ← pow_two, ← pow_two, hu]
  ring

/-- The reduced quadratic coefficient at independent real coordinate x
and momentum p. The dual is normalized by the canonical pairing. -/
theorem tensor_quadratic (hk : 0 < k) (hu : b^2+d^2 = 1) (x p : ℝ) :
    let y := rescale s background
    let v := x • stretch s (polarizedMode k b d)
    let P := p • tensorDual s k b d
    pairing P ((kernel 1).A y P) + pairing (hessianAt y (curvature 1) v) v / 2 =
      ((Real.exp (s/2))^3)⁻¹ * p^2 + Real.exp (s/2) * (k:ℝ)^2 * x^2 / 4 := by
  dsimp only
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, tensorDual_kinetic s k b d hk hu,
    tensor_hessian_mixed, polarizedMode_pairing hk]
  rw [← pow_two b, ← pow_two d, hu]
  ring

#print axioms scaledOrigin_critical
#print axioms scaledOrigin_tangent
#print axioms tensorDual_shift
#print axioms tensorDual_dilation
#print axioms tensor_kinetic_mixed
#print axioms tensor_hessian_mixed
#print axioms tensor_potential
#print axioms tensor_quadratic
end ADM.Quantum.HJ
