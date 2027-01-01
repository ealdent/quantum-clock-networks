import TorusGravitonBase

/-! # Normalized de Sitter tensor mode at signed frequency `k`

In the phase `k (1 - exp (-t))`, the auxiliary pair `waveH, waveP` is a
harmonic oscillator. The shear in `q` and the rescaling in `p` convert this
rotation into the de Sitter evolution and preserve its Wronskian.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Real (exp sin cos)
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

variable {k : ℝ}

def waveAngle (k t : ℝ) : ℝ := k * (1 - exp (-t))

def waveH (k t : ℝ) : ℂ :=
  (cos (waveAngle k t) : ℂ) +
    ((sin (waveAngle k t) : ℂ) + (cos (waveAngle k t) : ℂ) / (k : ℂ)) * Complex.I

def waveP (k t : ℝ) : ℂ :=
  -(sin (waveAngle k t) : ℂ) +
    ((cos (waveAngle k t) : ℂ) - (sin (waveAngle k t) : ℂ) / (k : ℂ)) * Complex.I

def q (k t : ℝ) : ℂ := (exp (-t) : ℂ) * waveH k t - waveP k t / (k : ℂ)
def p (k t : ℝ) : ℂ := (exp t : ℂ) * waveP k t

theorem q_zero (k : ℝ) : q k 0 = 1 := by
  simp [q, waveH, waveP, waveAngle]
  ring

theorem p_zero (k : ℝ) : p k 0 = Complex.I := by
  simp [p, waveP, waveAngle]

private theorem angle_deriv (k t : ℝ) :
    HasDerivAt (waveAngle k) (k * exp (-t)) t := by
  refine ((((hasDerivAt_id' t).neg.exp).const_sub 1).const_mul k).congr_deriv ?_
  simp

private theorem waveH_deriv (k t : ℝ) :
    HasDerivAt (waveH k) ((k : ℂ) * exp (-t) * waveP k t) t := by
  have hc := (angle_deriv k t).cos.ofReal_comp
  have hs := (angle_deriv k t).sin.ofReal_comp
  refine (hc.add ((hs.add (hc.div_const (k : ℂ))).mul_const Complex.I)).congr_deriv ?_
  simp only [waveP, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private theorem waveP_deriv (k t : ℝ) :
    HasDerivAt (waveP k) (-(k : ℂ) * exp (-t) * waveH k t) t := by
  have hc := (angle_deriv k t).cos.ofReal_comp
  have hs := (angle_deriv k t).sin.ofReal_comp
  refine (hs.neg.add ((hc.sub (hs.div_const (k : ℂ))).mul_const Complex.I)).congr_deriv ?_
  simp only [waveH, Complex.ofReal_mul, Complex.ofReal_neg]
  ring

theorem q_deriv (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (q k) ((k : ℂ) * exp (-3*t) * p k t) t := by
  have hscale : (exp (-3*t) : ℂ) * exp t = (exp (-t) : ℂ) * exp (-t) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have he := (hasDerivAt_id' t).neg.exp.ofReal_comp
  refine ((he.mul (waveH_deriv k t)).sub
    ((waveP_deriv k t).div_const (k : ℂ))).congr_deriv ?_
  simp only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
  calc
    _ = (k : ℂ) * ((exp (-t) : ℂ) * exp (-t)) * waveP k t := by
      have hk' := Complex.ofReal_ne_zero.mpr hk
      field_simp
      ring
    _ = _ := by rw [← hscale]; unfold p; ring

theorem p_deriv (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (p k) (-(k : ℂ) * exp t * q k t) t := by
  refine ((Real.hasDerivAt_exp t).ofReal_comp.mul (waveP_deriv k t)).congr_deriv ?_
  unfold q
  have hk' := Complex.ofReal_ne_zero.mpr hk
  field_simp
  ring

/-- Recover the normalized canonical momentum from the wave. -/
theorem p_eq_velocity (hk : k ≠ 0) (t : ℝ) :
    p k t = (exp (3*t) : ℂ) * deriv (q k) t / (k : ℂ) := by
  have hs : (exp (3*t) : ℂ) * exp (-3*t) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show 3*t + -3*t = 0 by ring]
    simp
  rw [(q_deriv hk t).deriv]
  have hk' := Complex.ofReal_ne_zero.mpr hk
  apply (eq_div_iff hk').mpr
  linear_combination -((k : ℂ) * p k t) * hs

/-- The second derivative exists everywhere, with real de Sitter coefficients. -/
theorem q_tt (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (q k))
      ((-3 : ℝ) • deriv (q k) t - (k^2 * exp (-2*t)) • q k t) t := by
  have hs : (exp (-2*t) : ℂ) = (exp (-3*t) : ℂ) * exp t := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -3*t + t = -2*t by ring]
  have hq : deriv (q k) = fun u => (k : ℂ) * exp (-3*u) * p k u :=
    funext fun u => (q_deriv hk u).deriv
  have he := (((hasDerivAt_id' t).const_mul (-3)).exp.ofReal_comp).const_mul (k : ℂ)
  rw [hq]
  refine (he.mul (p_deriv hk t)).congr_deriv ?_
  simp only [Complex.real_smul]
  push_cast at hs ⊢
  rw [hs]
  ring

/-- Every real projection, in particular the real and imaginary parts, solves
the real transverse-traceless wave equation. -/
theorem q_tt_real (hk : k ≠ 0) (L : ℂ →L[ℝ] ℝ) (t : ℝ) :
    deriv (deriv (L ∘ q k)) t + 3 * deriv (L ∘ q k) t +
      k^2 * exp (-2*t) * L (q k t) = 0 := by
  have he : deriv (L ∘ q k) = L ∘ deriv (q k) := by
    funext u
    exact (L.hasFDerivAt.comp_hasDerivAt u (q_deriv hk u).differentiableAt.hasDerivAt).deriv
  rw [he, (L.hasFDerivAt.comp_hasDerivAt t (q_tt hk t)).deriv]
  simp only [map_sub, map_smul, smul_eq_mul, Function.comp_apply]
  ring

theorem wave_wronskian (k t : ℝ) : (conj (q k t) * p k t).im = 1 := by
  have hrot : (conj (waveH k t) * waveP k t).im = 1 := by
    simp only [waveH, waveP, Complex.mul_im, Complex.mul_re, Complex.conj_im, Complex.conj_re,
      Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.neg_re,
      Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    convert Real.sin_sq_add_cos_sq (waveAngle k t) using 1
    ring
  calc
    _ = exp (-t) * exp t * (conj (waveH k t) * waveP k t).im := by
      simp only [q, p, Complex.mul_im, Complex.mul_re, Complex.conj_im, Complex.conj_re,
        Complex.sub_im, Complex.sub_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, hrot, one_mul]

#print axioms q_zero
#print axioms p_zero
#print axioms q_deriv
#print axioms p_deriv
#print axioms p_eq_velocity
#print axioms q_tt
#print axioms q_tt_real
#print axioms wave_wronskian

end ADM.Quantum.Osgood.Pair
