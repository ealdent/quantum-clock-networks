import TorusGravitonWaveSqueeze

/-! # Uniform large-frequency limit of the squeezing parameter

The exact residual is a unit complex number minus `p`, divided by
`k cosh(t) (q - i p)`. The Wronskian controls both terms uniformly, even
on the full real time axis and for either sign of the frequency.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Real (exp cos sin cosh tanh)
open Filter
set_option maxHeartbeats 1200000

variable {k : ℝ}

private theorem wave_unit (x : ℝ) :
    ‖(sin x : ℂ) + (cos x : ℂ) * Complex.I‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  convert Real.sin_sq_add_cos_sq x using 1 <;> ring

private theorem wave_rot_cancel (hk : k ≠ 0) (t : ℝ) :
    (k : ℂ) * (waveH k t + Complex.I * waveP k t) =
      (sin (waveAngle k t) : ℂ) + (cos (waveAngle k t) : ℂ) * Complex.I := by
  unfold waveH waveP
  have hk' := Complex.ofReal_ne_zero.mpr hk
  field_simp
  linear_combination
    ((k : ℂ) * cos (waveAngle k t) - sin (waveAngle k t)) * Complex.I_sq

private theorem wave_project (k t : ℝ) :
    (v k t - (-(tanh t : ℂ))) * (cosh t : ℂ) * waveDen k t =
      (exp t : ℂ) * q k t + Complex.I * ((exp (-t) : ℂ) * p k t) := by
  have hv : v k t * waveDen k t = waveNum k t :=
    div_mul_cancel₀ _ (wave_den_ne k t)
  have ht : (tanh t : ℂ) * cosh t = (Real.sinh t : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne')
  calc
    _ = (cosh t : ℂ) * (v k t * waveDen k t) +
        ((tanh t : ℂ) * cosh t) * waveDen k t := by ring
    _ = _ := by
      rw [hv, ht, Real.cosh_eq, Real.sinh_eq]
      unfold waveNum waveDen
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_ofNat]
      ring

/-- Cancellation before taking norms removes all growth in the phase. -/
theorem wave_cancellation (hk : k ≠ 0) (t : ℝ) :
    (v k t - (-(tanh t : ℂ))) * (k : ℂ) * (cosh t : ℂ) * waveDen k t =
      ((sin (waveAngle k t) : ℂ) + (cos (waveAngle k t) : ℂ) * Complex.I) - p k t := by
  have ha : (exp t : ℂ) * exp (-t) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hq : (exp t : ℂ) * q k t = waveH k t - p k t / (k : ℂ) := by
    rw [q, mul_sub, ← mul_assoc, ha, one_mul, p, mul_div_assoc]
  have hp : (exp (-t) : ℂ) * p k t = waveP k t := by
    rw [p, ← mul_assoc, mul_comm (exp (-t) : ℂ), ha, one_mul]
  calc
    _ = (k : ℂ) * ((v k t - (-(tanh t : ℂ))) * (cosh t : ℂ) * waveDen k t) := by ring
    _ = _ := by
      rw [wave_project, hq, hp, ← wave_rot_cancel hk t]
      have hk' := Complex.ofReal_ne_zero.mpr hk
      field_simp
      ring

private theorem wave_p_bound (k t : ℝ) : ‖p k t‖ ≤ ‖waveDen k t‖ := by
  have h : waveNum k t - waveDen k t = 2 * Complex.I * p k t := by
    unfold waveNum waveDen
    ring
  have hb := norm_sub_le (waveNum k t) (waveDen k t)
  rw [h, norm_mul, norm_mul, Complex.norm_I, mul_one] at hb
  norm_num at hb
  linarith [wave_num_lt_den k t]

/-- A global estimate retaining the decay in both time directions. -/
theorem v_scaled_bound (hk : k ≠ 0) (t : ℝ) :
    ‖v k t - (-(tanh t : ℂ))‖ * |k| * cosh t ≤ 3 / 2 := by
  have hw := congrArg norm (wave_cancellation hk t)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos t)] at hw
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (wave_den_ne k t))).mp
  rw [hw]
  refine (norm_sub_le _ _).trans ?_
  rw [wave_unit]
  linarith [wave_p_bound k t, wave_den_bound k t]

theorem v_bound (hk : k ≠ 0) (t : ℝ) :
    ‖v k t - (-(tanh t : ℂ))‖ ≤ 2 / |k| := by
  apply (le_div_iff₀ (abs_pos.mpr hk)).mpr
  have hn := mul_nonneg (norm_nonneg (v k t - (-(tanh t : ℂ)))) (abs_nonneg k)
  exact (le_mul_of_one_le_right hn (Real.one_le_cosh t)).trans
    ((v_scaled_bound hk t).trans (by norm_num))

theorem v_uniform_global :
    TendstoUniformly v (fun t => -(tanh t : ℂ)) (comap (fun k : ℝ => |k|) atTop) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hb : ∀ᶠ k : ℝ in comap (fun k : ℝ => |k|) atTop, 2 / ε < |k| :=
    tendsto_comap.eventually (eventually_gt_atTop _)
  filter_upwards [hb] with k hk t
  have hk' : 0 < |k| := lt_trans (by positivity) hk
  rw [dist_comm, dist_eq_norm]
  refine (v_bound (abs_pos.mp hk') t).trans_lt ((div_lt_iff₀ hk').mpr ?_)
  rw [mul_comm]
  exact (div_lt_iff₀ hε).mp hk

theorem v_uniform (T : ℝ) :
    TendstoUniformlyOn v (fun t => -(tanh t : ℂ)) (comap (fun k : ℝ => |k|) atTop)
      {t : ℝ | |t| ≤ T} :=
  v_uniform_global.tendstoUniformlyOn

#print axioms wave_cancellation
#print axioms v_scaled_bound
#print axioms v_bound
#print axioms v_uniform_global
#print axioms v_uniform

end ADM.Quantum.Osgood.Pair
