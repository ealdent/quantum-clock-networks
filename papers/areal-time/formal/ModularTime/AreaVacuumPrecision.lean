import ModularTime.AreaVacuumAllowance

/-! Exact equality of the clipped-score lower bound with the
optimal allocation of the derivative cost of the clock envelope. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open MeasureTheory Filter Set
set_option maxHeartbeats 1400000
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {J b : α → ℝ} {m M B z : ℝ}

omit [MeasurableSpace α] in
theorem dual_identity (J : α → ℝ) (hz : 0 < z) (x : α) :
    2*weight J z x-J x*weight J z x^2 =
      weight J z x + fill J z x/z^2 := by
  unfold weight fill
  rcases le_total (J x) z with ha|ha
  · rw [max_eq_left ha,max_eq_left (sub_nonneg.mpr ha)]
    field_simp
    ring
  · rw [max_eq_right ha,max_eq_right (sub_nonpos.mpr ha)]
    have hp := hz.trans_le ha
    field_simp
    ring

theorem precision_dual (hj : Measurable J) (hl : ∀ x, m ≤ J x)
    (hz : 0 < z) (he : volumeAt μ J z=4*B) :
    (∫ x, 2*weight J z x-J x*weight J z x^2 ∂μ)-4*B/z^2 =
      ∫ x, weight J z x ∂μ := by
  simp_rw [dual_identity J hz]
  rw [integral_add (weight_int hj hz) ((fill_int hj hl z).div_const _),
    integral_div,← volumeAt,he,add_sub_cancel_right]

theorem square_bound (j t : ℝ) (a : ℝ) (h : 0 < j+t) :
    2*a-(j+t)*a^2 ≤ 1/(j+t) := by
  rw [le_div_iff₀ h]
  linarith only [sq_nonneg (1-(j+t)*a)]

omit [MeasurableSpace α] in
theorem support_bound (hj : ∀ x, 0 < J x) (hb : ∀ x, 0 ≤ b x)
    (hz : 0 < z) (x : α) :
    weight J z x + (fill J z x-b x)/z^2 ≤ 1/(J x+b x) := by
  have hw : 0 < weight J z x :=
    one_div_pos.mpr (hz.trans_le (le_max_left _ _))
  have hu : weight J z x ≤ 1/z := one_div_le_one_div_of_le hz (le_max_left _ _)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hu 2) (hb x)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hm
  have hh := square_bound _ _ (weight J z x) (add_pos_of_pos_of_nonneg (hj x) (hb x))
  rw [sub_div]
  linarith only [hm,hh,dual_identity J hz x]

theorem optimal (hj : Measurable J) (hl : ∀ x, m ≤ J x)
    (hm : 0 < m) (hz : 0 < z) (he : volumeAt μ J z=4*B)
    (hb : ∀ x, 0 ≤ b x) (hi : Integrable b μ) (hc : ∫ x, b x ∂μ ≤ 4*B) :
    (∫ x, weight J z x ∂μ) ≤ ∫ x, 1/(J x+b x) ∂μ := by
  have hu : Integrable (fun x => 1/(J x+b x)) μ := by
    have hmeas : AEStronglyMeasurable (fun x => 1/(J x+b x)) μ :=
      (aemeasurable_const.div (hj.aemeasurable.add hi.aemeasurable)).aestronglyMeasurable
    refine Integrable.of_bound hmeas (1/m) ?_
    filter_upwards with x
    have hh := (hl x).trans (le_add_of_nonneg_right (hb x))
    rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (hm.trans_le hh))]
    exact one_div_le_one_div_of_le hm hh
  have hf := fill_int (μ:=μ) hj hl z
  have ht := integral_mono ((weight_int hj hz).add ((hf.sub hi).div_const (z^2)))
    hu (support_bound (fun x => hm.trans_le (hl x)) hb hz)
  simp only [Pi.sub_apply,Pi.add_apply] at ht
  have hr : Integrable (fun x => (fill J z x-b x)/z^2) μ := (hf.sub hi).div_const _
  rw [integral_add (weight_int hj hz) hr,integral_div,integral_sub hf hi,← volumeAt,he] at ht
  exact (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))).trans ht

end ModularTime.Gowdy.VacuumReadout
