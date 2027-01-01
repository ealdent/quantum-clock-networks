import ModularTime.AreaEarlyRiemann

/-! The coefficient in the information of N consecutive doublets.
Also handles a finite limiting value of N times the area. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1300000

def majorant (x : ℝ) := ((2/π)^2+(4/π)^2)*(1/(1+x^2))

theorem information_envelope : Envelope information majorant where
  meas := (sensitivity_cont.measurable.comp measurable_log).pow_const (2:ℕ)
  cont := fun _ hx =>
    (sensitivity_cont.continuousAt.comp (continuousAt_log hx.ne')).pow 2
  int := (integrableOn_Ioi_deriv_of_nonneg' (a:=(0:ℝ))
    (fun x _ => hasDerivAt_arctan x) (fun x _ => by positivity)
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).const_mul _
  bound := by
    intro x y hx hxy
    rw [norm_eq_abs,abs_of_pos (information_pos y)]
    exact (information_bound (hx.trans_le hxy)).trans
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (add_le_add le_rfl (pow_le_pow_left₀ hx.le hxy 2))) (by positivity))

def band (a : ℝ) := ∫ x in Ioc 0 a, information x

theorem band_pos {a : ℝ} (ha : 0 < a) : 0 < band a := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (information_pos x).le)
    (information_int.mono_set Ioc_subset_Ioi_self)).mpr
  have he : Function.support information = univ :=
    eq_univ_of_forall fun x => (information_pos x).ne'
  rw [he,Measure.restrict_apply_univ,volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr ha

variable {t : ℕ → ℝ} {N : ℕ → ℕ}

theorem information_full (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop atTop) :
    Tendsto (fun k => t k * ∑ j ∈ Finset.range (N k),
      information ((↑j+1)*t k)) atTop (𝓝 total) :=
  mesh_full information_envelope hp ht hn

theorem information_finite (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    {a : ℝ} (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop (𝓝 a)) :
    Tendsto (fun k => t k * ∑ j ∈ Finset.range (N k),
      information ((↑j+1)*t k)) atTop (𝓝 (band a)) :=
  mesh_finite information_envelope hp ht hn

theorem band_limit : Tendsto band atTop (𝓝 total) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 information_int tendsto_id
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [id_eq,intervalIntegral.integral_of_le hx]
  rfl

end ModularTime.Gowdy.Early
