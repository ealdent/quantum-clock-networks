import GowdyVolumeUVSpeedDelta

/-! # A two-sided logarithmic detector limit -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Transfer a translated response to a sharp detector. The same estimate
allows any error bounded by a fixed multiple of the step size. -/
theorem log_transfer {F y : ℝ → ℝ} {c A r C : ℝ} (hd : HasDerivAt F r c)
    (he : ∀ᶠ h : ℝ in 𝓝[≠] 0, |y h - F (c+displacement A h)| ≤ C * |h|) :
    Tendsto (fun h => (y h - F c) / (h * scaleLog h))
       (𝓝[≠] 0) (𝓝 (r * logCoeff A)) := by
  have hz : Tendsto (fun h => (y h - F (c+displacement A h)) / (h * scaleLog h))
       (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop scaleLog_top)
    filter_upwards [he, self_mem_nhdsWithin, scaleLog_top.eventually (eventually_gt_atTop 0)]
       with h hh hn hp
    have hn' : h ≠ 0 := hn
    rw [sub_zero,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hp]
    have ht := div_le_div_of_nonneg_right hh (mul_nonneg (abs_nonneg h) hp.le)
    rw [mul_comm |h|]
    rwa [mul_comm |h|,mul_div_mul_right _ _ (abs_ne_zero.mpr hn')] at ht
  have hw := (hd.tendsto_slope_zero.comp (displacement_zero A)).mul (displacement_limit A)
  have hz' := hz.add hw
  rw [zero_add] at hz'
  refine hz'.congr' ?_
  filter_upwards [((tendsto_nhdsWithin_iff.mp (displacement_zero A)).2)] with h hn
  have hn' : displacement A h ≠ 0 := hn
  simp only [Function.comp_apply,smul_eq_mul]
  rw [← div_eq_inv_mul,div_mul_div_comm,mul_comm (displacement A h),
    mul_div_mul_right _ _ hn',← add_div, sub_add_sub_cancel]

theorem log_infinite {F : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Tendsto (fun h => F h / (h * scaleLog h)) (𝓝[≠] 0) (𝓝 r)) :
    Tendsto (fun h => F h / h) (𝓝[≠] 0) atTop := by
  refine (hf.pos_mul_atTop hr scaleLog_top).congr' ?_
  filter_upwards [scaleLog_top.eventually (eventually_gt_atTop 0)] with h hp
  rw [← div_div,div_mul_cancel₀ _ hp.ne']

#print axioms log_transfer
#print axioms log_infinite

end ADM.Gowdy.VolumeUV
