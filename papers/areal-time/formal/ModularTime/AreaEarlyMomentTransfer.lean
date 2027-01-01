import ModularTime.AreaEarlyEnergyIntegral

/-! Transfer a positive mass through a derivative with vanishing
endpoints. This avoids assuming integrability of the new profile. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 850000

theorem ray_primitive {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0))
    (hc : ∀ x, 0 < x → ContinuousAt g x) :
    ContinuousWithinAt (fun b => ∫ t in (0:ℝ)..b, g t) (Ici 0) 0 ∧
      ∀ x, 0 < x → HasDerivAt (fun b => ∫ t in (0:ℝ)..b, g t) (g x) x := by
  have hj {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable g volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact hi.mono (fun _ h => h.1) le_rfl
  constructor
  · have h := intervalIntegral.continuousOn_primitive_interval' (hj zero_le_one)
      left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact (h 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE zero_lt_one)
  intro x hx
  exact intervalIntegral.integral_hasDerivAt_right (hj hx.le)
    ⟨Ioi 0,Ioi_mem_nhds hx,hi.aestronglyMeasurable⟩ (hc x hx)

theorem transfer_mass {g f H : ℝ → ℝ} (hi : IntegrableOn g (Ioi 0))
    (hc : ∀ x, 0 < x → ContinuousAt g x)
    (hn : ∀ x, 0 < x → 0 ≤ f x) (hz : H 0 = 0)
    (ha : ContinuousWithinAt H (Ici 0) 0) (hb : Tendsto H atTop (𝓝 0))
    (hd : ∀ x, 0 < x → HasDerivAt H (g x - f x) x) :
    IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0:ℝ), f x) = ∫ x in Ioi (0:ℝ), g x := by
  let F := fun x => (∫ t in (0:ℝ)..x, g t)-H x
  obtain ⟨h0,h1⟩ := ray_primitive hi hc
  have h2 : ContinuousWithinAt F (Ici 0) 0 := h0.sub ha
  have h3 : Tendsto F atTop (𝓝 (∫ x in Ioi (0:ℝ), g x)) := by
    simpa only [sub_zero] using (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).sub hb
  have h4 (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt F (f x) x := by
    simpa only [sub_sub_cancel] using (h1 x hx).sub (hd x hx)
  have hj := integrableOn_Ioi_deriv_of_nonneg h2 h4 hn h3
  refine ⟨hj,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h2 h4 hj h3]
  simp [F,hz]

theorem kernel_pos (x : ℝ) : 0 < kernel x := (exp_pos _).trans_le (kernel_lower x)

theorem kernel_decay (n : ℕ) :
    Tendsto (fun x : ℝ => x^n * kernel x) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul (2^(n+1))
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_nonneg (by positivity) (kernel_pos _).le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  apply (mul_le_mul_of_nonneg_left (kernel_upper x) (pow_pos hx n).le).trans_eq
  simp only [Function.comp_apply,id_eq,neg_div,div_pow,pow_succ]
  field_simp

end ModularTime.Gowdy.Early
