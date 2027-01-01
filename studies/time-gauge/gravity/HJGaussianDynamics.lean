import HJGaussian

/-! # Time evolution from a complex Riccati width

The imaginary part controls normalization. Its derivative accounts for
the real part of the scalar term in the logarithmic time derivative.
The phase integral supplies the imaginary part of that term.
-/
noncomputable section
namespace ADM.Quantum.HJ.Gaussian
open MeasureTheory
open scoped Real Topology
set_option maxHeartbeats 640000

theorem rhs_im (a k : ℝ) (K : ℂ) :
    (rhs a k K).im = -4 * K.re * K.im * (a^3)⁻¹ := by
  have e : rhs a k K =
      ((-2 * (a^3)⁻¹ : ℝ):ℂ) * K^2 - ((a * k^2 / 2 : ℝ):ℂ) := by
    simp only [rhs, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_div]
  rw [e, Complex.sub_im, Complex.ofReal_im, sub_zero, sq, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

theorem amplitude_deriv {b : ℝ} (hb : 0 < b) :
    HasDerivAt amplitude (amplitude b / (4*b)) b := by
  have hp := Real.pi_pos
  have h₁ := div_pos hb hp
  have h₂ := Real.sqrt_pos.mpr h₁
  have h₃ := Real.sqrt_pos.mpr h₂
  convert (((hasDerivAt_id' b).div_const π).sqrt h₁.ne').sqrt h₂.ne' using 1
  rw [amplitude]
  field_simp
  rw [Real.sq_sqrt h₂.le]
  ring_nf
  rw [← div_eq_mul_inv, Real.sq_sqrt h₁.le]
  field_simp

variable (a : ℝ → ℝ) (K : ℝ → ℂ) (k : ℝ)

theorem phase_deriv (ha : Continuous a) (ha0 : ∀ t, 0 < a t)
    (hK : Continuous K) (t : ℝ) : HasDerivAt (phase a K) ((K t).im / (a t)^3) t := by
  have h : Continuous (fun s => (K s).im / (a s)^3) :=
    (Complex.continuous_im.comp hK).div (ha.pow 3) (fun s => pow_ne_zero 3 (ha0 s).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem amplitude_dt (t : ℝ) (hK : HasDerivAt K (rhs (a t) k (K t)) t)
    (hp : 0 < (K t).im) : HasDerivAt (fun s => amplitude (K s).im)
      (-(K t).re * ((a t)^3)⁻¹ * amplitude (K t).im) t := by
  have e : HasDerivAt (fun s => (K s).im) (rhs (a t) k (K t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hK
  rw [rhs_im] at e
  convert (amplitude_deriv hp).comp t e using 1
  field_simp

private theorem phase_algebra (z w c e r : ℂ) :
    (-z.re * r * c) * e + c * (e * (Complex.I * (w - z.im * r))) =
    (Complex.I * w - z * r) * (c * e) := by
  linear_combination -(r*c*e) * Complex.re_add_im z

/-- Actual derivative on the real time axis. Only continuity of the
background and a pointwise positive width are needed. -/
theorem dt (ha : Continuous a) (ha0 : ∀ t, 0 < a t)
    (hK : ∀ t, HasDerivAt K (rhs (a t) k (K t)) t) (t x : ℝ) (hp : 0 < (K t).im) :
    HasDerivAt (fun s => psi a K s x)
      ((Complex.I * (rhs (a t) k (K t) * (x:ℂ)^2 / 2) -
        K t * ((a t:ℂ)^3)⁻¹) * psi a K t x) t := by
  have hC : Continuous K := continuous_iff_continuousAt.mpr fun s => (hK s).continuousAt
  have hP := (phase_deriv a K ha ha0 hC t).ofReal_comp
  have hE : HasDerivAt (fun s => exponent a K s x)
      (Complex.I * (rhs (a t) k (K t) * (x:ℂ)^2 / 2 - ((K t).im / (a t)^3 : ℝ))) t :=
    ((((hK t).mul_const ((x:ℂ)^2)).div_const 2).sub hP).const_mul Complex.I
  convert (amplitude_dt a K k t (hK t) hp).ofReal_comp.mul hE.cexp using 1
  rw [psi, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv _ ((a t:ℂ)^3)]
  exact (phase_algebra _ _ _ _ _).symm

theorem schrodinger (ha : Continuous a) (ha0 : ∀ t, 0 < a t)
    (hK : ∀ t, HasDerivAt K (rhs (a t) k (K t)) t) (t x : ℝ) (hp : 0 < (K t).im) :
    Complex.I * deriv (fun s => psi a K s x) t =
      -((a t:ℂ)^3)⁻¹ * deriv (deriv (psi a K t)) x +
      (a t:ℂ) * (k:ℂ)^2 * (x:ℂ)^2 * psi a K t x / 4 := by
  rw [(dt a K k ha ha0 hK t x hp).deriv, (dxx a K t x).deriv, ← mul_assoc,
    mul_sub, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I, rhs]
  ring

#print axioms rhs_im
#print axioms amplitude_deriv
#print axioms phase_deriv
#print axioms amplitude_dt
#print axioms dt
#print axioms schrodinger
end ADM.Quantum.HJ.Gaussian
