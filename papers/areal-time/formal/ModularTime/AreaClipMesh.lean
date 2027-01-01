import ModularTime.AreaClipSymbol

/-! Two uniform controls on the interpolation from sampled observations.
They hold for each frequency, without a moment assumption on a trial wave. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {p c x R : ℝ}

theorem sin_cubic {z : ℝ} (hz : |z| ≤ 1) :
    |z| - |sin z| ≤ |z|^3 := by
  have h := (abs_sub_abs_le_abs_sub z (sin z)).trans
    (show |z-sin z| ≤ |z|^3/6+|z|^4*(5/96) by
      have e : z-sin z=z^3/6-(sin z-(z-z^3/6)) := by ring
      rw [e]
      apply (abs_sub _ _).trans
      rw [abs_div,abs_pow,abs_of_pos (show (0:ℝ)<6 by norm_num)]
      exact add_le_add le_rfl (sin_bound hz))
  have hm : |z|^4 ≤ |z|^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hz
  linarith only [h,hm,show 0 ≤ |z|^3 by positivity]

theorem loss (hp : 0 < p) (hR : R ≤ 2*p) (hx : |x| ≤ R) :
    |x|-chord p x ≤ R^3/(4*p^2) := by
  have hp' : 0 < 2*p := by positivity
  have hz : |x/(2*p)| ≤ 1 := by
    rw [abs_div,abs_of_pos hp',div_le_one hp']
    exact hx.trans hR
  have hb := mul_le_mul_of_nonneg_left (sin_cubic hz) hp'.le
  rw [mul_sub,abs_div,abs_of_pos hp',mul_div_cancel₀ _ hp'.ne',div_pow,
     ← mul_div_assoc,show 2*p*|x|^3/(2*p)^3=|x|^3/(4*p^2) by field_simp; ring] at hb
  exact hb.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity))

theorem low (hp : 0 < p) (hc : 0 ≤ c) (hR : R ≤ 2*p) (hx : |x| ≤ R) :
    excess c x ^ 2 ≤ leftOver p c x ^ 2 + R^4/(2*p^2) := by
  have he : 0 ≤ excess c x := le_max_right _ _
  have hl : 0 ≤ leftOver p c x := le_max_right _ _
  have hu : excess c x ≤ R := max_le (by linarith) ((abs_nonneg x).trans hx)
  have ho : leftOver p c x ≤ excess c x :=
    max_le_max (sub_le_sub_right (chord_upper hp x) _) le_rfl
  have hr : 0 ≤ R := (abs_nonneg x).trans hx
  have hm : excess c x ≤ R^3/(4*p^2)+leftOver p c x := by
    apply max_le _ (by positivity)
    have hf : chord p x-c ≤ leftOver p c x := le_max_left _ _
    linarith only [hf,loss hp hR hx]
  have hf := mul_le_mul (show excess c x-leftOver p c x ≤ R^3/(4*p^2) from
      sub_le_iff_le_add.mpr hm)
    (show excess c x+leftOver p c x ≤ 2*R by linarith only [hu,ho])
    (by positivity) (by positivity)
  rw [show R^3/(4*p^2)*(2*R)=R^4/(2*p^2) by field_simp; ring] at hf
  nlinarith only [hf]

theorem second (hp : 0 < p) (c : ℝ) (hx : |x| ≤ π*p) :
    x^2 ≤ π^2/2*(c^2+leftOver p c x ^ 2) := by
  have ht : chord p x-c ≤ leftOver p c x := le_max_left _ _
  have ha : |x| ≤ (c+leftOver p c x)*(π/2) := by
    have h := (chord_lower hp hx).trans (show chord p x ≤ c+leftOver p c x by linarith)
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at h
    linarith only [h]
  have h := pow_le_pow_left₀ (abs_nonneg x) ha 2
  rw [sq_abs] at h
  nlinarith only [h,sq_nonneg (π*(c-leftOver p c x))]

end ModularTime.Gowdy.HistoryReader.Cutoff
