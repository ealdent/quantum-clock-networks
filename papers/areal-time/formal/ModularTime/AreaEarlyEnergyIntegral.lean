import ModularTime.AreaEarlyEnergyLow

/-! Exact integrated energy of the frequency profile. All moments,
normalizations and boundary terms come from the defining real integrals. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 370000

theorem scaled_rate_high :
    Tendsto (fun x => x^2*(rate 1 x-1)) atTop (𝓝 (1/8)) := by
  have h := tendsto_const_nhds.div (((rate_high 1).add_const 1).const_mul 4)
    (by norm_num) (a:=(1:ℝ))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp := rate_pos 1 x
  have hq := rate_sq 1 x
  unfold q at hq
  simp only [Pi.div_apply]
  field_simp at hq ⊢
  linear_combination -hq

theorem surface_high : Tendsto surface atTop (𝓝 0) := by
  have hp : Tendsto (fun x => x^2*(posPower x-1)) atTop (𝓝 (-(1/8))) := by
    apply (power_second_high.comp tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,posPower,exp_log hx]
  have ht := ((hp.add (pos_high.div_const 4)).add
    ((slope_high_limit.sub cross_high_limit).div_const 2)).sub scaled_rate_high
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [surface_expansion hx,response,exp_log hx]
  ring

def energyPrimitive (x : ℝ) := (surface x+(∫ t in (0:ℝ)..x, mismatch t)/4)/2

theorem mismatch_interval {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable mismatch volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  exact mismatch_moment.1.mono (fun _ h => h.1) le_rfl

theorem energy_zero : energyPrimitive 0 = 0 := by simp [energyPrimitive,surface]

theorem energy_initial : ContinuousWithinAt energyPrimitive (Ici 0) 0 := by
  have hc : ContinuousWithinAt (fun b => ∫ t in (0:ℝ)..b, mismatch t) (Icc 0 1) 0 := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (mismatch_interval zero_le_one) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact h 0 (left_mem_Icc.mpr zero_le_one)
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hi := hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
  have hs : ContinuousWithinAt surface (Ioi 0) 0 := by
    unfold ContinuousWithinAt
    rw [show surface 0 = 0 by simp [surface]]
    exact surface_low
  exact (hs.add (hi.div_const 4)).div_const 2

theorem energy_deriv (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivAt energyPrimitive (density x) x := by
  have hp : 0 < x := hx
  have hc : ContinuousAt mismatch x := by
    have ha := atten_cont
    have hh := (position_deriv hp).continuousAt
    change ContinuousAt (fun t => (posPower t-atten (1/(2*t)))/t) x
    fun_prop (disch := positivity)
  have hm : StronglyMeasurableAtFilter mismatch (𝓝 x) volume :=
    ⟨Ioi 0,Ioi_mem_nhds hp,mismatch_moment.1.aestronglyMeasurable⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (mismatch_interval hp.le) hm hc
  convert ((surface_deriv hp).add (hd.div_const 4)).div_const 2 using 1
  ring

theorem energy_final :
    Tendsto energyPrimitive atTop (𝓝 ((eulerMascheroniConstant+log 2)/8)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 mismatch_moment.1 tendsto_id
  rw [mismatch_moment.2] at h
  convert (surface_high.add (h.div_const 4)).div_const 2 using 2
  ring

theorem energy_continuum :
    IntegrableOn density (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), density x) = (eulerMascheroniConstant+log 2)/8 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg energy_initial energy_deriv
    (fun _ h => density_nonneg h) energy_final
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto energy_initial energy_deriv hi energy_final,
    energy_zero,sub_zero]

end ModularTime.Gowdy.Early
