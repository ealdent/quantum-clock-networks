import ModularTime.AreaEarlyHamiltonian

/-! Leading small-product energy and vanishing boundary term. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology
set_option maxHeartbeats 1350000

theorem scaled_rate_low :
    Tendsto (fun x => x*rate 1 x) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h := (((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (a:=0) tendsto_id).pow
    2).add_const (1/4)).sqrt
  rw [show (0:ℝ)^2+1/4=(1/2:ℝ)^2 by norm_num,sqrt_sq (by norm_num)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos hp (rate_pos _ _)).le).mp
  rw [id_eq,sq_sqrt (by positivity),mul_pow,rate_sq,q]
  field_simp

theorem scaled_position_low :
    Tendsto (fun x => posPower x/x/(log x)^2) (𝓝[>] 0) (𝓝 (2/π)) := by
  apply (raw_power_limit.comp tendsto_log_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [posPower,Function.comp_apply,exp_log (show 0 < x from hx)]

theorem density_low :
    Tendsto (fun x => density x/(log x)^2) (𝓝[>] 0) (𝓝 (1/(2*π))) := by
  have hl := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hc := (response_limit.comp tendsto_log_nhdsGT_zero).div_atTop hl
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl2 := (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp hl
  have hd := ((slope_cont.tendsto _).comp hx).div_atTop hl2
  have hr := scaled_rate_low.div_atTop hl2
  have ha := ((((hx.pow 2).add_const (1/4)).mul scaled_position_low).add
    ((hd.sub hc).div_const 2)).sub hr
  rw [show ((0:ℝ)^2+1/4)*(2/π)+(0-0)/2-0=1/(2*π) by ring] at ha
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx'
  have hp : 0 < x := hx'
  simp only [Function.comp_apply,density_eq,oscillatorSum,momPower,q]
  field_simp
  ring

theorem surface_low : Tendsto surface (𝓝[>] 0) (𝓝 0) := by
  have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have ht := hh.mul density_low
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with x hx hu
  have hp : 0 < x := hx
  have h1 : log x ≠ 0 := (log_neg hp hu).ne
  simp only [Function.comp_apply,neg_neg,exp_log hp,neg_sq,surface]
  field_simp

end ModularTime.Gowdy.Early
