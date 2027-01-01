import TorusGravitonSurveyBase
import TorusGravitonSurveyWaveBase
import TorusGravitonSurveyWaveMode

/-! # The two-endpoint high-frequency vacuum profile -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Real (exp sin cos sinh cosh tanh)
open Edge (aa bb cc dd angle)
set_option maxHeartbeats 1200000

/-- Leading numerator and denominator at a free phase. -/
private def principalNum (x t θ : ℝ) : ℂ :=
  ↑(2 * sinh (x - t) * cos θ) - Complex.I * ↑(2 * sinh (x + t) * sin θ)

private def principalDen (x t θ : ℝ) : ℂ :=
  ↑(2 * cosh (x - t) * cos θ) + Complex.I * ↑(2 * cosh (x + t) * sin θ)

private theorem principal_gap (x t θ : ℝ) :
    ‖principalDen x t θ‖ ^ 2 - ‖principalNum x t θ‖ ^ 2 = 4 := by
  simp only [principalDen, principalNum, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination
    4 * cos θ ^ 2 * Real.cosh_sq_sub_sinh_sq (x - t) +
    4 * sin θ ^ 2 * Real.cosh_sq_sub_sinh_sq (x + t) +
    4 * Real.sin_sq_add_cos_sq θ

private theorem principal_ratio (x t θ : ℝ) :
    principalNum x t θ / principalDen x t θ = profile x t (turn θ) := by
  have hphase : (cos θ : ℂ) + sin θ * Complex.I = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hturn : turn θ = ((cos θ : ℂ) - sin θ * Complex.I) / ((cos θ : ℂ) + sin θ * Complex.I) := by
    have hm : (cos θ : ℂ) - sin θ * Complex.I = Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
        Complex.ofReal_sin, neg_mul, sub_eq_add_neg]
    rw [turn, hm, hphase, ← Complex.exp_sub]
    congr 1
    ring
  have hp : (cos θ : ℂ) + sin θ * Complex.I ≠ 0 := by
    rw [hphase]
    exact Complex.exp_ne_zero _
  have hx := Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have ht := Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hs : 2 * (cosh x : ℂ) * cosh t * ((cos θ : ℂ) + sin θ * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx) ht) hp
  symm
  rw [profile, mob, hturn, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Complex.ofReal_div, Complex.ofReal_div, ← mul_div_mul_left _ _ hs]
  congr 1
  all_goals
    field_simp
    simp only [principalNum, principalDen, Real.sinh_sub, Real.sinh_add, Real.cosh_sub,
      Real.cosh_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring

/-- The two remainders differ only by the sign of the final-time contribution. -/
private def residual (k x t θ σ : ℝ) : ℂ :=
  ↑((exp x + σ * exp t) * sin θ / k) +
    Complex.I * ↑((exp (-t) - exp (-x)) * cos θ / k + sin θ / k ^ 2)

private theorem residual_eq (k x t : ℝ) :
    diskNum k x t - principalNum x t (angle k x t) = residual k x t (angle k x t) 1 ∧
    diskDen k x t - principalDen x t (angle k x t) = residual k x t (angle k x t) (-1) := by
  constructor <;> apply Complex.ext
  all_goals
    simp only [diskNum, diskDen, diskQ, diskP, aa, bb, cc, dd, principalNum, principalDen,
      residual, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Real.sinh_eq, Real.cosh_eq, show -(x - t) = t - x by ring, show -(x + t) = -x - t by ring]
    ring

private theorem residual_bound {a k x t σ : ℝ} (θ : ℝ) (hk : 1 ≤ |k|)
    (hx : |x| ≤ a) (ht : |t| ≤ a) (hσ : |σ| = 1) :
    ‖residual k x t θ σ‖ ≤ (3 * exp a + 1) / |k| := by
  have hr : |exp x + σ * exp t| ≤ 2 * exp a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul, abs_of_pos (Real.exp_pos x), abs_of_pos (Real.exp_pos t),
      two_mul]
    exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hx).2)
      (Real.exp_le_exp.mpr (abs_le.mp ht).2)
  have hi : |exp (-t) - exp (-x)| ≤ exp a := by
    have h₁ := Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp hx).1)
    have h₂ := Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp ht).1)
    exact abs_le.mpr ⟨by linarith [Real.exp_pos (-t)], by linarith [Real.exp_pos (-x)]⟩
  unfold residual
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine (add_le_add le_rfl (abs_add_le _ _)).trans ?_
  rw [abs_div, abs_mul, abs_div, abs_mul, abs_div, abs_pow]
  calc
    _ ≤ 2 * exp a / |k| + (exp a / |k| + 1 / |k|) := by
      refine add_le_add (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
        (add_le_add (div_le_div_of_nonneg_right ?_ (abs_nonneg _)) ?_)
      · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans hr
      · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hi
      · exact div_le_div₀ zero_le_one (Real.abs_sin_le_one θ) (zero_lt_one.trans_le hk)
          (by nlinarith)
    _ = _ := by ring

/-- A uniform inverse-frequency error bound for both signs of the frequency. -/
theorem profile_error_bound {a k x t : ℝ} (hk : 1 ≤ |k|) (hx : |x| ≤ a) (ht : |t| ≤ a) :
    ‖disk k x t - profile x t (turn (angle k x t))‖ ≤ (3 * exp a + 1) / |k| := by
  have hk₀ := abs_pos.mp (zero_lt_one.trans_le hk)
  obtain ⟨hN, hD⟩ := residual_eq k x t
  set θ := angle k x t
  have hlt : ‖principalNum x t θ‖ < ‖principalDen x t θ‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [principal_gap x t θ]
  have hpos := (norm_nonneg _).trans_lt hlt
  have hp : ‖profile x t (turn θ)‖ ≤ 1 := by
    rw [← principal_ratio, norm_div, div_le_one hpos]
    exact hlt.le
  have hcancel : (disk k x t - profile x t (turn θ)) * diskDen k x t =
      residual k x t θ 1 - profile x t (turn θ) * residual k x t θ (-1) := by
    rw [sub_mul, disk_eq, div_mul_cancel₀ _ (disk_den_ne hk₀ x t), ← hN, ← hD,
      mul_sub, ← principal_ratio, div_mul_cancel₀ _ (norm_pos_iff.mp hpos)]
    ring
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (disk_den_ne hk₀ x t))).mp
  rw [← norm_mul, hcancel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ (3 * exp a + 1) / |k| + (3 * exp a + 1) / |k| :=
      add_le_add (residual_bound θ hk hx ht (by norm_num))
        ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
          (residual_bound θ hk hx ht (by norm_num)))
    _ ≤ _ := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (disk_den_bound hk₀ x t) (by positivity)

/-- The leading phase is retained while the error vanishes uniformly on each time box. -/
theorem profile_limit (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ k x t : ℝ, M ≤ |k| → |x| ≤ a → |t| ≤ a →
      ‖disk k x t - profile x t (turn (Edge.angle k x t))‖ < ε := by
  refine ⟨(3 * exp a + 1) / ε + 1, by positivity, ?_⟩
  intro k x t hk hx ht
  have h₁ : 1 ≤ |k| := le_trans (le_add_of_nonneg_left (by positivity)) hk
  refine (profile_error_bound h₁ hx ht).trans_lt ((div_lt_iff₀ (zero_lt_one.trans_le h₁)).mpr ?_)
  rw [mul_comm ε]
  exact (div_lt_iff₀ he).mp ((lt_add_one _).trans_le hk)

#print axioms profile_error_bound
#print axioms profile_limit

end ADM.Quantum.Osgood.Pair.Survey
