import Formal.ClockSelectorGap

/-!
At a fixed supercritical strength the first oscillation eventually
wins and the exact gap decays like the inverse square of the tick count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {m : ℕ}

open Real Filter Topology

theorem longer : Tendsto (fun m : ℕ => 2*(m+1)) atTop atTop :=
  tendsto_atTop_mono (fun m => by change m ≤ 2*(m+1);omega) (tendsto_id (α:=ℕ))

theorem rate_scale :
    Tendsto (fun m : ℕ => ((m:ℝ)+1)^2 * rate m) atTop (𝓝 (π^2)) := by
  have h := (Circle.base_limit.comp longer).div_const 4
  rw [show 4*π^2/4 = π^2 by ring] at h
  refine h.congr (fun m => ?_)
  simp only [Function.comp_apply,rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  ring

theorem slow : Tendsto rate atTop (𝓝 0) := by
  have h := Circle.correction_limit.mul tendsto_one_div_atTop_nhds_zero_nat
  rw [zero_mul] at h
  refine (h.comp longer).congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply,rate,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  field_simp

theorem gap_scale {δ a : ℝ} (h : δ < a) :
    Tendsto (fun m : ℕ => ((m:ℝ)+1)^2 * margin m δ a) atTop (𝓝 (a*π^2)) := by
  have e := slow.const_mul a
  rw [mul_zero] at e
  refine (rate_scale.const_mul a).congr' ?_
  filter_upwards [e.eventually (gt_mem_nhds (sub_pos.mpr h))] with m f
  rw [margin,min_eq_right (le_of_lt f)];ring

theorem five : rate 5 = 2-√3 := by
  have h := Real.cos_two_mul' (π/12)
  rw [show 2*(π/12) = π/6 by ring,Real.cos_pi_div_six] at h
  unfold rate Circle.baseRate
  norm_num
  linarith [Real.sin_sq_add_cos_sq (π/12)]

end ClockNetwork.Selection
