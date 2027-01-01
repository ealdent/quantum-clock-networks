import ModularTime.AreaEarlySecondTail

/-! High-frequency limits with fully evaluated constants. In particular
the cross moment, not a frequency error, leads the excitation. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 1400000

theorem cross_second_high :
    Tendsto (fun x => x^2*(1/2-x*response (log x))) atTop (𝓝 (3/16)) := by
  have h := second_tail bessel_int bessel_mass.2 bessel_second.1
  rw [bessel_second.2,show 3/8*(π/2)/π=3/16 by field_simp;norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [response,exp_log hx]
  rfl

theorem slope_second_high :
    Tendsto (fun x => x^2*(1/2-x*rawSlope x)) atTop (𝓝 (9/16)) := by
  have h := second_tail kernel_mass.1 kernel_mass.2 kernel_second.1
  rw [kernel_second.2,show 3/8*(3*(π/2))/π=9/16 by field_simp;norm_num] at h
  exact h

theorem canonical_cross_high :
    Tendsto (fun x => x^3*crossPower x) atTop (𝓝 (1/8)) := by
  have hp : Tendsto (fun x => x^2*(posPower x-1)) atTop (𝓝 (-(1/8))) := by
    apply (power_second_high.comp tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,posPower,exp_log hx]
  have h := cross_second_high.add (hp.div_const 2)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [crossPower]
  field_simp
  ring

theorem defect_product {x : ℝ} (hx : 0 < x) :
    (rate 1 x*posPower x-1)*(rate 1 x*posPower x+1) =
    (crossPower x)^2+posPower x*(response (log x)-rawSlope x)/x := by
  have h := normalised hx
  rw [momPower,← rate_sq] at h
  linear_combination h

theorem position_defect_high :
    Tendsto (fun x => x^4*(rate 1 x*posPower x-1)) atTop (𝓝 (3/16)) := by
  have hr := (canonical_cross_high.div_atTop (tendsto_id (α:=ℝ))).pow 2
  have ha := (hr.add (pos_high.mul (slope_second_high.sub cross_second_high))).div
    (((rate_high 1).mul pos_high).add_const 1) (by norm_num)
  norm_num at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp := rate_pos 1 x
  have hq : 0 < posPower x := power_pos _
  rw [Pi.div_apply,div_eq_iff (by positivity),mul_assoc (x^4),defect_product hx]
  field_simp
  ring

theorem ground_gap {x : ℝ} (hx : 0 < x) :
    transported.excess x =
      ((rate 1 x*posPower x-1)^2+(crossPower x)^2)/(rate 1 x*posPower x) := by
  have hp := rate_pos 1 x
  have hq : 0 < posPower x := power_pos _
  change rate 1 x*posPower x+momPower x/rate 1 x-2 = _
  field_simp
  linear_combination normalised hx

theorem ground_gap_high :
    Tendsto (fun x => x^6*transported.excess x) atTop (𝓝 (1/64)) := by
  have hr := (position_defect_high.div_atTop (tendsto_id (α:=ℝ))).pow 2
  have ha := (hr.add (canonical_cross_high.pow 2)).div
    ((rate_high 1).mul pos_high) (by norm_num)
  norm_num at ha
  refine ha.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hp := rate_pos 1 x
  have hq : 0 < posPower x := power_pos _
  rw [Pi.div_apply,ground_gap hx]
  field_simp

end ModularTime.Gowdy.Early
