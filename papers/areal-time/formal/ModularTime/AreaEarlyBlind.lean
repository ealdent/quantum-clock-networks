import ModularTime.AreaEarlyPenalty

/-! Endpoints and consistency when no area scale is supplied.
Here a,b are 1 + log(v/N) at the two endpoints above cutoff,
and q is the log extrapolation in units of the square root of N. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Set Topology
set_option maxHeartbeats 1500000

theorem width_cap {a b u n : ℝ} (ha : 0 < a) (hu : a ≤ u) (hb : u ≤ b)
    (hn : 0 ≤ n) :
    n/u^2*(u-a)^2 ≤ n*(b-a)^2/b^2 := by
  have hu' := ha.trans_le hu
  have hb' := hu'.trans_le hb
  have h : (u-a)/u ≤ (b-a)/b := by
    rw [div_le_div_iff₀ hu' hb']
    linarith only [mul_le_mul_of_nonneg_left hb ha.le]
  have h' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hu) hu'.le) h 2) hn
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc] at h'
  rwa [div_mul_eq_mul_div]

theorem narrow_width {a b n : ℝ} (ha : 0 < a) (hb : a ≤ b) (hn : 4 ≤ n)
    (hk : n*(b-a)^2/b^2 < 1) : b < 2*a := by
  rw [div_lt_iff₀ (sq_pos_of_pos (ha.trans_le hb)),one_mul] at hk
  by_contra! h
  have hs := pow_le_pow_left₀ (ha.trans_le hb).le (show b ≤ 2*(b-a) by linarith) 2
  linarith only [hs,hk,mul_le_mul_of_nonneg_right hn (sq_nonneg (b-a))]

variable {v n q r w : ℕ → ℝ} {c C D : ℝ}

theorem min_scale (hv : Tendsto v atTop atTop) (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => min (v k) (n k)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hv.eventually (eventually_ge_atTop b),
    hn.eventually (eventually_ge_atTop b)] with k hk hl
  exact le_min hk hl

theorem blind_vanish (hv : Tendsto v atTop atTop) (hn : Tendsto n atTop atTop)
    (hq : Tendsto q atTop (𝓝 0)) (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (hb : ∀ᶠ k in atTop, r k ≤ C*((1+log (min (v k) (n k))^2)/min (v k) (n k)+
      q k^2+q k)) : Tendsto r atTop (𝓝 0) := by
  have hm := min_scale hv hn
  have h₁ := (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hm
  have h₂ := hm.const_div_atTop 1
  have h := (((h₂.add h₁).add (hq.pow 2)).add hq).const_mul C
  simp only [Function.comp_def,one_mul,add_zero,← add_div,zero_pow (by decide : 2 ≠ 0),
    mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h hr hb

theorem blind_iff (hn : Tendsto n atTop atTop) (hv : ∀ k, 0 < v k) (hnp : ∀ k, 0 < n k)
    (hc : 0 < c) (hd : 0 < D)
    (hw : ∀ k, D ≤ w k)
    (hr : ∀ k, c*min (w k) (1/min (v k) (n k)+q k^2) ≤ r k ∧
      r k ≤ C*(1/min (v k) (n k)+q k^2)) :
    Tendsto r atTop (𝓝 0) ↔ Tendsto v atTop atTop ∧ Tendsto q atTop (𝓝 0) := by
  have hp (k) := lt_min (hv k) (hnp k)
  constructor
  · intro h
    have h₁ := h.div_const c
    rw [zero_div] at h₁
    have h₂ : ∀ᶠ k in atTop, 1/min (v k) (n k)+q k^2 ≤ r k/c := by
      filter_upwards [h₁.eventually (gt_mem_nhds hd)] with k hk
      have h₃ : min (w k) (1/min (v k) (n k)+q k^2) ≤ r k/c :=
        (le_div_iff₀ hc).mpr (by rw [mul_comm];exact (hr k).1)
      exact (min_le_iff.mp h₃).resolve_left (not_le.mpr (lt_of_lt_of_le hk (hw k)))
    have h₃ : Tendsto (fun k => (min (v k) (n k))⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun k => inv_pos.mpr (hp k)⟩
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
        (Eventually.of_forall fun k => (inv_pos.mpr (hp k)).le)
      filter_upwards [h₂] with k hk
      rw [one_div] at hk
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hk
    have hm := tendsto_inv_nhdsGT_zero.comp h₃
    simp only [Function.comp_def,inv_inv] at hm
    refine ⟨tendsto_atTop_mono (fun k => min_le_left _ _) hm,?_⟩
    have hq : Tendsto (fun k => q k^2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
        (Eventually.of_forall fun k => sq_nonneg _) ?_
      filter_upwards [h₂] with k hk
      exact (le_add_of_nonneg_left (one_div_pos.mpr (hp k)).le).trans hk
    have hs := hq.sqrt
    simp only [sqrt_sq_eq_abs,sqrt_zero] at hs
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [norm_eq_abs] using hs)
  rintro ⟨h,hq⟩
  have h₁ := (((min_scale h hn).const_div_atTop 1).add (hq.pow 2)).const_mul C
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ _
    (Eventually.of_forall fun k => (hr k).2)
  filter_upwards with k
  exact (mul_pos hc (lt_min (hd.trans_le (hw k))
    (add_pos_of_pos_of_nonneg (one_div_pos.mpr (hp k)) (sq_nonneg _)))).le.trans (hr k).1

end ModularTime.Gowdy.Early
