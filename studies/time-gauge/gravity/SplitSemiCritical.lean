import SplitSemiCriticalPhysical

/-! # The exact threshold seen by the normalized three-normal test -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {d : ℕ → ℝ}

private theorem ratio_pos (j : ℕ) : 0 < Three.scale j / count (W.index j) :=
  div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) (count_pos _))
    (lambda_pos _ (W.index_ge j))) (count_pos _)

private theorem critical_factor (hd : ∀ᶠ j in atTop, d j ≠ 0) :
    (fun j => critical j (d j)) =ᶠ[atTop]
      fun j => ((-((d j ^ 2 * count (W.index j)) *
        (Three.scale j / count (W.index j))) : ℝ) : ℂ) := by
  filter_upwards [hd] with j hj
  rw [critical_eq j (d j) hj, mul_assoc, mul_div_cancel₀ _ (count_pos (W.index j)).ne']

theorem critical_limit_iff (hd : ∀ᶠ j in atTop, d j ≠ 0) (L : ℝ) :
    Tendsto (fun j => critical j (d j)) atTop (𝓝 (-3 * (L : ℂ))) ↔
    Tendsto (fun j => d j ^ 2 * count (W.index j)) atTop (𝓝 L) := by
  have z : -3 * (L : ℂ) = ((-(L * 3) : ℝ) : ℂ) := by push_cast; ring
  rw [tendsto_congr' (critical_factor hd), z, Filter.tendsto_ofReal_iff]
  constructor
  · intro h
    have t := h.neg.div Three.scale_ratio (by norm_num)
    simp only [neg_neg] at t
    rw [mul_div_cancel_right₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at t
    exact t.congr fun j => mul_div_cancel_right₀ _ (ratio_pos j).ne'
  · intro h
    exact (h.mul Three.scale_ratio).neg

theorem critical_zero_iff (hd : ∀ᶠ j in atTop, d j ≠ 0) :
    Tendsto (fun j => critical j (d j)) atTop (𝓝 0) ↔
    Tendsto (fun j => d j ^ 2 * count (W.index j)) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_zero, mul_zero] using critical_limit_iff hd 0

theorem critical_bottom_iff (hd : ∀ᶠ j in atTop, d j ≠ 0) :
    Tendsto (fun j => (critical j (d j)).re) atTop atBot ↔
    Tendsto (fun j => d j ^ 2 * count (W.index j)) atTop atTop := by
  have e : (fun j => (critical j (d j)).re) =ᶠ[atTop]
      fun j => -((d j ^ 2 * count (W.index j)) * (Three.scale j / count (W.index j))) := by
    filter_upwards [critical_factor hd] with j hj
    rw [hj, Complex.ofReal_re]
  rw [tendsto_congr' e]
  constructor
  · intro h
    have t := tendsto_neg_atBot_atTop.comp h
    simp only [Function.comp_def, neg_neg] at t
    have r := Three.scale_ratio.inv₀ (by norm_num)
    exact (t.atTop_mul_pos (by norm_num) r).congr fun j =>
      mul_inv_cancel_right₀ (ratio_pos j).ne' _
  · intro h
    exact tendsto_neg_atTop_atBot.comp (h.atTop_mul_pos (by norm_num) Three.scale_ratio)

#print axioms critical_limit_iff
#print axioms critical_zero_iff
#print axioms critical_bottom_iff

end ADM.Split.Semi
