import ModularTime.AreaReadWidth

/-! Scale the reciprocal test with the available width. The tangent
is affine in root mean square, so mixing conditional laws cannot help. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1500000

theorem arctan_support {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    arctan v ≤ arctan u + 1/(1+u^2)*(v-u) := by
  have sec (a b : ℝ) (h : a < b) := exists_hasDerivAt_eq_slope arctan
    (fun x => 1/(1+x^2)) h continuous_arctan.continuousOn
    (fun t _ => hasDerivAt_arctan t)
  rcases lt_trichotomy u v with h|rfl|h
  · obtain ⟨c,hc,he⟩ := sec u v h
    have hs := one_div_le_one_div_of_le (by positivity : 0 < 1+u^2)
      (add_le_add_left (pow_le_pow_left₀ hu hc.1.le 2) 1)
    dsimp at he
    rw [he,div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp
  obtain ⟨c,hc,he⟩ := sec v u h
  have hs := one_div_le_one_div_of_le (by positivity : 0 < 1+c^2)
    (add_le_add_left (pow_le_pow_left₀ (hv.trans hc.1.le) hc.2.le 2) 1)
  dsimp at he
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at hs
  linarith only [hs]

variable {a b s : ℝ}

theorem scale_mean (ha : 0 < a) (hb : 0 < b) :
    b^2 * mean (a*b) ≤ b*mean a + (1-b)*edge a := by
  have hp := pi_pos
  have h := arctan_support (u := π/a) (v := π/(a*b)) (by positivity) (by positivity)
  unfold mean edge
  calc
    _ ≤ b^2 * ((arctan (π/a)+1/(1+(π/a)^2)*(π/(a*b)-π/a))/(π*(a*b))) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp

def tangent (a s : ℝ) := peak a + 2*width a*mean a*(s-width a)

theorem tangent_balance (ha : 0 < a) (b : ℝ) :
    (a^2+width a^2)*(b*mean a + (1-b)*edge a) = tangent a (b*width a) := by
  rw [tangent,peak_eq ha]
  linear_combination (b-1)*width_balance ha

theorem test_tangent (ha : 0 < a) (hs : 0 < s) :
    ((a*(s/width a))^2+s^2) * mean (a*(s/width a)) ≤ tangent a s := by
  have hw := width_pos ha
  let b := s/width a
  have hb : 0 < b := by unfold b; positivity
  have he : b*width a = s := div_mul_cancel₀ _ hw.ne'
  calc
    _ = (a^2+width a^2)*(b^2*mean (a*b)) := by
      change ((a*b)^2+s^2)*mean (a*b) = _
      rw [← he]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (scale_mean ha hb)
        (show 0 ≤ a^2+width a^2 by positivity)
      rwa [tangent_balance ha,he] at h

theorem tangent_mono (ha : 0 < a) : Monotone (tangent a) := by
  intro x y h
  have ht := width_pos ha
  have hm := mean_pos ha
  unfold tangent
  gcongr

end ModularTime.Gowdy.HistoryReader.Read
