import ModularTime.SineSlope

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


variable {x : ℝ}

theorem sine_increase : StrictMonoOn sine (Ioc 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun y h => (sine_slope _ h.1.ne').continuousAt.continuousWithinAt
  intro y h
  rw [interior_Ioc] at h
  rw [(sine_slope y h.1.ne').deriv]
  have a : 0 < cos (y/2) := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩
  exact div_pos (mul_pos (mul_pos (by norm_num) a) (shape_pos h.1 (by linarith [h.2,pi_pos])))
    (pow_pos h.1 _)

theorem sine_decrease : StrictAntiOn sine (Icc π (2*π)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun y h => (sine_slope _ (pi_pos.trans_le h.1).ne').continuousAt.continuousWithinAt
  intro y h
  rw [interior_Icc] at h
  have p := pi_pos.trans h.1
  rw [(sine_slope y p.ne').deriv]
  have a : cos (y/2) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [h.2,pi_pos])
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) a) (shape_pos p h.2.le))
    (pow_pos p _)

theorem sine_tail (h : 2*π ≤ x) : sine x < top := by
  have r : 0 < x := by linarith [pi_pos]
  rw [sine,top,div_lt_div_iff₀ (pow_pos r 2) pi_pos]
  nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_sin x) pi_pos.le,
    mul_le_mul_of_nonneg_right h r.le, mul_le_mul_of_nonneg_right h pi_pos.le,pi_gt_three]

theorem sine_off (h : 0 ≤ x) (ne : x ≠ π) : sine x < top := by
  rcases h.eq_or_lt with v|v
  · simpa [← v,sine] using top_pos
  rw [← sine_pi]
  rcases ne.lt_or_gt with r|r
  · exact sine_increase ⟨v,r.le⟩ ⟨pi_pos,le_rfl⟩ r
  by_cases t : x ≤ 2*π
  · exact sine_decrease ⟨le_rfl,by linarith⟩ ⟨r.le,t⟩ r
  rw [sine_pi]
  exact sine_tail (le_of_not_ge t)

theorem sine_nonneg (h : 0 ≤ x) : 0 ≤ sine x :=
  div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (sin_le h))) (sq_nonneg _)

theorem abs_sine (x : ℝ) : |sine x| = sine |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (sine_nonneg h)]
  rw [abs_of_nonpos h,← abs_neg,← sine_odd,abs_of_nonneg (sine_nonneg (neg_nonneg.mpr h))]

theorem gain_abs (x : ℝ) : |gain x| ≤ 1 := by
  rw [gain,abs_div,abs_sine,abs_of_pos top_pos,div_le_one top_pos]
  by_cases e : |x| = π
  · rw [e,sine_pi]
  exact (sine_off (abs_nonneg _) e).le

theorem gain_eq (x : ℝ) : gain x ^ 2 = 1 ↔ |x| = π := by
  rw [← sq_abs,sq_eq_one_iff,or_iff_left (by linarith [abs_nonneg (gain x)] : |gain x| ≠ -1),
    gain,abs_div,abs_sine,abs_of_pos top_pos,div_eq_one_iff_eq top_pos.ne']
  exact ⟨fun h => by_contra fun ne => (sine_off (abs_nonneg _) ne).ne h,
    fun e => by rw [e,sine_pi]⟩


end ModularTime.SpectrumTest

