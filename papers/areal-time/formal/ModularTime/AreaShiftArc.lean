import Mathlib.Analysis.Real.Pi.Bounds
import ModularTime.AreaShiftStrict

/-! Elementary bounds for the difference between a chord and its arc,
and for the logarithmic integral at the exact history. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

theorem sine_lower {x : ℝ} (hx : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  let g (u : ℝ) := sin u-(u-u^3/6)
  have hd (u : ℝ) : HasDerivAt g (cos u-(1-u^2/2)) u := by
    convert (hasDerivAt_sin u).sub ((hasDerivAt_id' u).sub
      ((hasDerivAt_pow 3 u).div_const 6)) using 1
    norm_num
    ring
  have hm : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => (hd u).hasDerivWithinAt)
    exact fun _ _ => sub_nonneg.mpr one_sub_sq_div_two_le_cos
  have h := hm (left_mem_Ici) hx hx
  simpa [g] using h

theorem chord_quartic (t : ℝ) : t^2-chord t ≤ t^4/12 := by
  have h := sine_lower (show 0 ≤ |t|/2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have h2 := sq_nonneg (|t|-2*sin (|t|/2))
  have h3 : chord t = 4*sin (|t|/2)^2 := by
    rw [sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_abs,chord]
    ring
  rw [h3,← sq_abs t,show t^4=|t|^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]]
  linarith only [h1,h2]

theorem arc_ratio {t : ℝ} (ht : |t| ≤ π) (hc : 0 < chord t) :
    t^2/chord t ≤ 5/2 := by
  have h1 : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  apply (div_le_iff₀ hc).mpr
  linarith only [chord_lower ht,mul_le_mul_of_nonneg_right h1 hc.le]

theorem log_majorant {a b : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (h1 : a-b ≤ a^2/12) (h2 : a/b ≤ 5/2) :
    (log a-log b)/b ≤ 35/96 := by
  have hp := hb.trans_le ha
  have hu := one_le_div hb |>.mpr ha
  have h := self_le_sinh_iff.mpr (log_nonneg hu)
  rw [sinh_log (div_pos hp hb)] at h
  rw [← log_div hp.ne' hb.ne']
  apply le_trans (div_le_div_of_nonneg_right h hb.le)
  calc
    _ = (a-b)*(a+b)/(2*a*b^2) := by field_simp; ring
    _ ≤ a^2/12*(a+b)/(2*a*b^2) := by gcongr
    _ = ((a/b)^2+a/b)/24 := by field_simp; ring
    _ ≤ (35:ℝ)/96 := by nlinarith [pow_le_pow_left₀ (div_pos hp hb).le h2 2]

end ModularTime.Gowdy.HistoryReader.Shift
