import TorusGravitonWave

/-! # First-order oscillation of the de Sitter squeeze

Multiplication by the leading unit phase lets us compare the exact numerator
and denominator separately. The Wronskian estimate in `v_scaled_bound` then
controls the denominator error even when time is unbounded.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Real (exp sin cos cosh tanh)

variable {k : ℝ}

/-- The coefficient of the signed inverse frequency, including its oscillation. -/
def waveCorrection (k t : ℝ) : ℂ :=
  Complex.I * (Complex.exp (-(↑(2 * waveAngle k t) : ℂ) * Complex.I) - (exp t : ℂ)) /
    ((2 * cosh t ^ 2 : ℝ) : ℂ)

theorem waveCorrection_im (k t : ℝ) :
    (waveCorrection k t).im = (cos (2 * waveAngle k t) - exp t) / (2 * cosh t ^ 2) := by
  rw [waveCorrection, Complex.div_ofReal_im, Complex.I_mul_im, Complex.sub_re,
    ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    Real.cos_neg, neg_zero, add_zero]

theorem waveCorrection_re (k t : ℝ) :
    (waveCorrection k t).re = sin (2 * waveAngle k t) / (2 * cosh t ^ 2) := by
  rw [waveCorrection, Complex.div_ofReal_re, Complex.I_mul_re, Complex.sub_im,
    ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    Real.sin_neg, zero_add, sub_zero, neg_neg]

private def waveCis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem waveCis_norm (x : ℝ) : ‖waveCis x‖ = 1 := by
  simp [waveCis, Complex.norm_exp]

private theorem waveCis_trig (x : ℝ) :
    waveCis x = (cos x : ℂ) + (sin x : ℂ) * Complex.I := by
  rw [waveCis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem correction_rotate (k t : ℝ) :
    waveCorrection k t * (((2 * cosh t ^ 2 : ℝ) : ℂ) * waveCis (waveAngle k t)) =
      (sin (waveAngle k t) : ℂ) + (cos (waveAngle k t) : ℂ) * Complex.I -
      (exp t : ℂ) * waveCis (waveAngle k t) * Complex.I := by
  have he : Complex.exp (-(↑(2 * waveAngle k t) : ℂ) * Complex.I) * waveCis (waveAngle k t) =
      waveCis (-waveAngle k t) := by
    unfold waveCis
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  have hs : waveCis (-waveAngle k t) * Complex.I =
      (sin (waveAngle k t) : ℂ) + (cos (waveAngle k t) : ℂ) * Complex.I := by
    rw [waveCis_trig, Real.sin_neg, Real.cos_neg, Complex.ofReal_neg]
    linear_combination -(sin (waveAngle k t) : ℂ) * Complex.I_sq
  have hc : ((2 * cosh t ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [waveCorrection, ← mul_assoc, div_mul_cancel₀ _ hc, mul_assoc, sub_mul, he, ← hs]
  ring

private theorem waveP_rotate (k t : ℝ) :
    waveP k t = (waveCis (waveAngle k t) - (sin (waveAngle k t) : ℂ) / (k : ℂ)) * Complex.I := by
  rw [waveP, waveCis_trig]
  linear_combination -(sin (waveAngle k t) : ℂ) * Complex.I_sq

private theorem momentum_error (hk : k ≠ 0) (t : ℝ) :
    ‖(k : ℂ) * ((exp t : ℂ) * waveCis (waveAngle k t) * Complex.I - p k t)‖ ≤ exp t := by
  have h : (k : ℂ) * ((exp t : ℂ) * waveCis (waveAngle k t) * Complex.I - p k t) =
      (exp t : ℂ) * (sin (waveAngle k t) : ℂ) * Complex.I := by
    rw [p, waveP_rotate]
    have hk' := Complex.ofReal_ne_zero.mpr hk
    field_simp
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private theorem den_error_id (hk : k ≠ 0) (t : ℝ) :
    (k : ℂ) * (waveDen k t - 2 * (cosh t : ℂ) * waveCis (waveAngle k t)) =
      (exp (-t) : ℂ) * (cos (waveAngle k t) : ℂ) * Complex.I - waveP k t -
      (exp t : ℂ) * (sin (waveAngle k t) : ℂ) := by
  have hp : Complex.I * p k t = -((exp t : ℂ) *
      (waveCis (waveAngle k t) - (sin (waveAngle k t) : ℂ) / (k : ℂ))) := by
    rw [p, waveP_rotate]
    linear_combination ((exp t : ℂ) *
      (waveCis (waveAngle k t) - (sin (waveAngle k t) : ℂ) / (k : ℂ))) * Complex.I_sq
  rw [waveDen, hp, q, waveH, waveCis_trig, Real.cosh_eq]
  push_cast
  have hk' := Complex.ofReal_ne_zero.mpr hk
  field_simp
  ring

private theorem den_error (hk : 1 ≤ |k|) (t : ℝ) :
    ‖(k : ℂ) * (waveDen k t - 2 * (cosh t : ℂ) * waveCis (waveAngle k t))‖ ≤
      4 * cosh t := by
  have hk' : 0 < |k| := lt_of_lt_of_le zero_lt_one hk
  have hp : ‖waveP k t‖ ≤ 2 := by
    rw [waveP_rotate, norm_mul, Complex.norm_I, mul_one]
    refine (norm_sub_le _ _).trans ?_
    rw [waveCis_norm, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith [(div_le_one hk').mpr ((Real.abs_sin_le_one (waveAngle k t)).trans hk)]
  rw [den_error_id (abs_pos.mp hk') t]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h₁ := mul_le_of_le_one_right (Real.exp_pos (-t)).le
    (Real.abs_cos_le_one (waveAngle k t))
  have h₂ := mul_le_of_le_one_right (Real.exp_pos t).le
    (Real.abs_sin_le_one (waveAngle k t))
  linarith [Real.cosh_eq t, Real.one_le_cosh t]

/-- The first-order remainder is uniform over both signs of frequency and
all real times, with an additional factor of decay in time. -/
theorem v_correction_scaled (hk : 1 ≤ |k|) (t : ℝ) :
    ‖(k : ℂ) * (v k t + (tanh t : ℂ)) - waveCorrection k t‖ * |k| * cosh t ≤ 4 := by
  have hk' := abs_pos.mp (lt_of_lt_of_le zero_lt_one hk)
  let z := (k : ℂ) * (v k t + (tanh t : ℂ))
  have hz : z = (v k t - (-(tanh t : ℂ))) * (k : ℂ) := by
    rw [sub_neg_eq_add, mul_comm]
  have hzc : ‖z * (cosh t : ℂ)‖ ≤ 3 / 2 := by
    rw [hz, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
    exact v_scaled_bound hk' t
  let E := waveCis (waveAngle k t)
  let L := ((2 * cosh t ^ 2 : ℝ) : ℂ) * E
  have herr : (k : ℂ) * ((z - waveCorrection k t) * L) =
      (k : ℂ) * ((exp t : ℂ) * E * Complex.I - p k t) -
        (z * (cosh t : ℂ)) * ((k : ℂ) * (waveDen k t - 2 * (cosh t : ℂ) * E)) := by
    have hw := correction_rotate k t
    unfold L E
    rw [hz]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hw ⊢
    linear_combination (k : ℂ) * wave_cancellation hk' t - (k : ℂ) * hw
  have hb : ‖(k : ℂ) * ((z - waveCorrection k t) * L)‖ ≤ 8 * cosh t := by
    rw [herr]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul (z * (cosh t : ℂ))]
    have hprod := mul_le_mul hzc (den_error hk t) (norm_nonneg _) (by norm_num)
    unfold E
    linarith [momentum_error hk' t, Real.cosh_eq t, Real.exp_pos (-t)]
  have hL : ‖L‖ = 2 * cosh t ^ 2 := by
    unfold L E
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), waveCis_norm, mul_one]
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * cosh t by positivity)).mp
  calc
    _ = ‖(k : ℂ) * ((z - waveCorrection k t) * L)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hL]
      unfold z
      ring
    _ ≤ 8 * cosh t := hb
    _ = _ := by ring

/-- Complex first-order estimate, with a time-independent constant. -/
theorem v_correction_bound (hk : 1 ≤ |k|) (t : ℝ) :
    ‖(k : ℂ) * (v k t + (tanh t : ℂ)) - waveCorrection k t‖ ≤ 4 / |k| := by
  apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hk)).mpr
  exact (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    (Real.one_le_cosh t)).trans (v_correction_scaled hk t)

/-- The original squeeze has a quadratic remainder after the oscillatory term. -/
theorem v_first_order (hk : 1 ≤ |k|) (t : ℝ) :
    ‖v k t + (tanh t : ℂ) - waveCorrection k t / (k : ℂ)‖ ≤
      4 / (|k| ^ 2 * cosh t) := by
  have hpos : 0 < |k| := lt_of_lt_of_le zero_lt_one hk
  have hk' := Complex.ofReal_ne_zero.mpr (abs_pos.mp hpos)
  have h := v_correction_scaled hk t
  rw [← mul_div_cancel₀ (waveCorrection k t) hk', ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs] at h
  apply (le_div_iff₀ (by positivity)).mpr
  convert h using 1
  ring

/-- The signed frequency multiplies the imaginary part of the squeeze. -/
theorem imag_bound_global (hk : 1 ≤ |k|) (t : ℝ) :
    |k * (v k t).im - (cos (2 * waveAngle k t) - exp t) / (2 * cosh t ^ 2)| ≤ 4 / |k| := by
  have h := (Complex.abs_im_le_norm _).trans (v_correction_bound hk t)
  simpa only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero, zero_mul, waveCorrection_im] using h

theorem imag_bound (T : ℝ) (hT : 0 ≤ T) : ∃ C ≥ (0 : ℝ), ∀ k t : ℝ,
    1 ≤ |k| → |t| ≤ T →
    |k * (v k t).im - (cos (2 * waveAngle k t) - exp t) / (2 * cosh t ^ 2)| ≤ C / |k| := by
  rcases hT.eq_or_lt with rfl | _
  · refine ⟨0, le_rfl, ?_⟩
    intro k t hk ht
    obtain rfl := abs_nonpos_iff.mp ht
    rw [(v_squeeze (abs_pos.mp (lt_of_lt_of_le zero_lt_one hk))).initial]
    simp [waveAngle]
  exact ⟨4, by norm_num, fun _ t hk _ => imag_bound_global hk t⟩

#print axioms waveCorrection_im
#print axioms waveCorrection_re
#print axioms v_correction_scaled
#print axioms v_correction_bound
#print axioms v_first_order
#print axioms imag_bound_global
#print axioms imag_bound

end ADM.Quantum.Osgood.Pair
