import ModularTime.AreaReadFejer

/-! Finite time lists blur a single history's phase by a symmetric
angle with second moment at most π²/(2n), including singular spectra. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1400000

theorem circle_interval (g : ℝ → ℝ) :
    (∫ t, g t ∂circle) = (1/(2*π)) * ∫ t in -π..π, g t := by
  rw [circle,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),smul_eq_mul]

theorem circle_shift {g : ℝ → ℝ} (hg : Function.Periodic g (2*π)) (x : ℝ) :
    (∫ t, g (t+x) ∂circle) = ∫ t, g t ∂circle := by
  rw [circle_interval,circle_interval,intervalIntegral.integral_comp_add_right]
  have h := hg.intervalIntegral_add_eq (-π+x) (-π)
  rw [show -π+x+2*π = π+x by ring,show -π+2*π=π by ring] at h
  rw [h]

theorem circle_reflect (g : ℝ → ℝ) :
    (∫ t, g (-t) ∂circle) = ∫ t, g t ∂circle := by
  rw [circle_interval,circle_interval,intervalIntegral.integral_comp_neg,neg_neg]

theorem fejer_center (n : ℕ) : (∫ t, t * fejer n t ∂circle) = 0 := by
  have h := circle_reflect (fun t => t * fejer n t)
  simp only [fejer_even,neg_mul,integral_neg] at h
  linarith only [h]

theorem cos_zero_mean (n : ℕ) [NeZero n] :
    (∫ t, cos (n*t) ∂circle) = 0 := by
  have h := integral_re (circle_int (harmonic_cont n))
  rw [harmonic_zero_mean _ (by exact_mod_cast NeZero.ne n)] at h
  simpa [RCLike.re_to_complex,harmonic,rotate_re] using h

theorem fejer_second (n : ℕ) [NeZero n] :
    (∫ t, t^2 * fejer n t ∂circle) ≤ π^2/2 := by
  have hc : Continuous (fun t : ℝ => cos (n*t)) := by fun_prop
  have h : (∫ t, t^2 * fejer n t ∂circle) ≤
      ∫ t, π^2/2 * (1-cos (n*t)) ∂circle := by
    refine integral_mono_ae (circle_int ((continuous_id'.pow _).mul (fejer_cont n)))
      (circle_int (continuous_const.mul (continuous_const.sub hc))) ?_
    filter_upwards [circle_support] with t ht
    have h1 := cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    have h2 : t^2 ≤ π^2/2 * (1-cos t) := by
      have hp := pi_pos
      field_simp at h1
      linarith only [h1]
    rw [← fejer_identity,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (fejer_bound n _).1
  rw [integral_const_mul,integral_sub (integrable_const _) (circle_int hc),
    cos_zero_mean n] at h
  simpa using h

theorem shifted_second (n : ℕ) [NeZero n] (x : ℝ) :
    (∫ t, t^2 * fejer n (t-x) ∂circle) ≤ n*x^2+π^2/2 := by
  let g (t : ℝ) := Grid.arcSquare t * fejer n (t-x)
  have hg : Function.Periodic g (2*π) := by
    intro t
    unfold g Grid.arcSquare
    rw [cos_add_two_pi,show t+2*π-x=t-x+2*π by ring,fejer_period n]
  have h : (∫ t, t^2 * fejer n (t-x) ∂circle) = ∫ t, g t ∂circle := by
    apply integral_congr_ae
    filter_upwards [circle_support] with t ht
    have he := arccos_cos (abs_nonneg t) (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    rw [cos_abs] at he
    simp only [g,Grid.arcSquare,he,sq_abs]
  rw [h,← circle_shift hg x]
  have hc := fejer_cont n
  have hu : Continuous (fun t => g (t+x)) := by
    unfold g Grid.arcSquare
    have hr : Continuous (Grid.arcSquare) :=
      (continuous_arccos.comp continuous_cos).pow _
    exact (hr.comp (by fun_prop : Continuous (fun t => t+x))).mul
      (hc.comp (by fun_prop : Continuous (fun t => t+x-x)))
  have hi : Integrable (fun t => t^2*fejer n t) circle :=
    circle_int ((continuous_id'.pow _).mul hc)
  have hj : Integrable (fun t => 2*x*(t*fejer n t)) circle :=
    circle_int (continuous_const.mul (continuous_id'.mul hc))
  have hk : Integrable (fun t => x^2*fejer n t) circle :=
    (circle_int hc).const_mul _
  have had : Integrable (fun t => t^2*fejer n t + 2*x*(t*fejer n t)) circle := hi.add hj
  have ha : Integrable (fun t => t^2*fejer n t + 2*x*(t*fejer n t) + x^2*fejer n t)
      circle := had.add hk
  refine (integral_mono (circle_int hu) ha ?_).trans ?_
  · intro t
    simp only [g,add_sub_cancel_right]
    convert mul_le_mul_of_nonneg_right (Grid.arc_square_le (t+x)) (fejer_bound n t).1 using 1
    ring
  rw [integral_add had hk,integral_add hi hj,integral_const_mul,fejer_center,
    integral_const_mul,fejer_mass]
  linarith only [fejer_second n]

end ModularTime.Gowdy.HistoryReader.Read
