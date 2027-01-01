import TorusSharpClip

/-! # Strict Gaussian reading of a saturated physical shear symbol -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 740000

variable {a k L t : ℝ}

open TorusAtlas.Clip (single identity_on)

def saturate (a x : ℝ) := max (-(a/2)) (min (a/2) x)

def meter (a k x : ℝ) := saturate a (clipped a k x)

theorem meter_continuous (a k : ℝ) : Continuous (meter a k) :=
  continuous_const.max (continuous_const.min (clipped_continuous a k))

theorem meter_bound (ha : 0 < a) (k x : ℝ) : |meter a k x| ≤ a/2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (half_pos ha).le) (min_le_left _ _)⟩

private theorem saturate_high {x : ℝ} (ha : 0 < a) (hx : a/2 ≤ x) :
    saturate a x = a/2 := by
  rw [saturate,min_eq_left hx,max_eq_right (neg_le_self (half_pos ha).le)]

private theorem saturate_low {x : ℝ} (hx : x ≤ -(a/2)) : saturate a x = -(a/2) :=
  max_eq_left ((min_le_right _ _).trans hx)

/-- Saturating the physical symbol removes the entire transition overshoot
and leaves the central linear portion exactly unchanged. -/
theorem meter_eq (ha : 0 < a) (k x : ℝ) : meter a k x = saturate a (k*x) := by
  unfold meter
  by_cases hp : a/2 ≤ k*x
  · exact (saturate_high ha (single_floor ha hp)).trans (saturate_high ha hp).symm
  by_cases hn : k*x ≤ -(a/2)
  · have he : clipped a k x ≤ -(a/2) := by
      have h : a/2 ≤ clipped a k (-x) :=
        single_floor ha (show a/2 ≤ k*(-x) by rw [mul_neg]; linarith)
      rw [clipped_odd] at h
      linarith
    exact (saturate_low he).trans (saturate_low hn).symm
  have hl : |k*x| ≤ a/2 := abs_le.mpr ⟨le_of_not_ge hn,le_of_not_ge hp⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,div_pow] at hs
  rw [clipped,single,identity_on ha (by norm_num at hs; exact hs)]

theorem meter_plateau (ha : 0 < a) (hk : 0 < k) {x : ℝ} (hx : a/k ≤ x) :
    meter a k x = a/2 := by
  rw [meter,clipped_plateau ha hk hx,saturate_high ha le_rfl]

theorem meter_atTop (ha : 0 < a) (hk : 0 < k) :
    Tendsto (meter a k) atTop (𝓝 (a/2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (a/k)] with x hx
  exact (meter_plateau ha hk hx).symm

theorem meter_atBot (ha : 0 < a) (hk : 0 < k) :
    Tendsto (meter a k) atBot (𝓝 (-(a/2))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-(a/k))] with x hx
  have he := clipped_plateau ha hk (show a/k ≤ -x by linarith)
  rw [clipped_odd] at he
  exact (saturate_low (show clipped a k x ≤ -(a/2) by linarith)).symm

theorem meter_mono (ha : 0 < a) (hk : 0 < k) : Monotone (meter a k) := by
  intro x y h
  rw [meter_eq ha,meter_eq ha]
  exact max_le_max le_rfl (min_le_min le_rfl (mul_le_mul_of_nonneg_left h hk.le))

/-- There is a strictly positive integrand difference near the translate
where the lower argument hits zero. No differentiation of the kink is used. -/
theorem meter_strict (ha : 0 < a) (hk : 0 < k) : StrictMono (smear (meter a k)) := by
  intro s t h
  let f (r x : ℝ) := kernel x 0 * meter a k (x+r/2)
  have hc (r : ℝ) : Continuous (f r) := by
    have hg : Continuous (fun x : ℝ => kernel x 0) := by unfold kernel; fun_prop
    exact hg.mul ((meter_continuous a k).comp (continuous_id.add continuous_const))
  have hi (r : ℝ) : Integrable (f r) :=
    Peak.weighted (f:=fun x => meter a k (x+r/2))
      ((meter_continuous a k).comp (continuous_id.add continuous_const))
      (fun x => meter_bound ha _ _) 0
  have hn : 0 ≤ f t - f s := fun x => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (meter_mono ha hk (show x+s/2 ≤ x+t/2 by linarith))
      (Peak.positive x 0).le)
  have hb : meter a k (-(s/2)+s/2) = 0 := by
    rw [neg_add_cancel,meter_eq ha,mul_zero,saturate,min_eq_right (half_pos ha).le,
      max_eq_right (neg_nonpos.mpr (half_pos ha).le)]
  have hp : 0 < meter a k (-(s/2)+t/2) := by
    rw [meter_eq ha,saturate]
    exact lt_max_of_lt_right (lt_min (half_pos ha) (mul_pos hk (by linarith)))
  have hh : 0 < (f t - f s) (-(s/2)) := by
    simp only [Pi.sub_apply,f,hb,mul_zero,sub_zero]
    exact mul_pos (Peak.positive _ _) hp
  rw [smear_translate,smear_translate]
  change (∫ x, f s x) < ∫ x, f t x
  rw [← sub_pos,← integral_sub (hi t) (hi s)]
  exact integral_pos_of_integrable_nonneg_nonzero ((hc t).sub (hc s))
    ((hi t).sub (hi s)) hn hh.ne'

theorem meter_range (ha : 0 < a) (hk : 0 < k) :
    range (smear (meter a k)) = Ioo (-(a/2)) (a/2) := by
  have h := meter_strict ha hk
  have h₁ := smear_atBot (meter_continuous a k) (meter_bound ha k) (meter_atBot ha hk)
  have h₂ := smear_atTop (meter_continuous a k) (meter_bound ha k) (meter_atTop ha hk)
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨lt_of_le_of_lt (le_of_tendsto h₁ ((eventually_le_atBot (t-1)).mono
      (fun _ hx => h.monotone hx))) (h (by linarith)),
      lt_of_lt_of_le (h (by linarith : t < t+1)) (ge_of_tendsto h₂
        ((eventually_ge_atTop (t+1)).mono (fun _ hx => h.monotone hx)))⟩
  · intro hy
    obtain ⟨r,hr⟩ := (h₁.eventually (gt_mem_nhds hy.1)).exists
    obtain ⟨t,ht⟩ := (h₂.eventually (lt_mem_nhds hy.2)).exists
    have hrt : r ≤ t := h.le_iff_le.mp (hr.le.trans ht.le)
    obtain ⟨z,_,hz⟩ := intermediate_value_Icc hrt
      (smear_continuous (meter_continuous a k) (meter_bound ha k)).continuousOn
      (show y ∈ Icc _ _ from ⟨hr.le,ht.le⟩)
    exact ⟨z,hz⟩

#print axioms meter_continuous
#print axioms meter_bound
#print axioms meter_eq
#print axioms meter_plateau
#print axioms meter_atTop
#print axioms meter_atBot
#print axioms meter_mono
#print axioms meter_strict
#print axioms meter_range

end ADM.Quantum.Sharp
