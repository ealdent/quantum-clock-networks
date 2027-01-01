import ModularTime.AreaFollowMetric

/-! The energy price for two close equally likely readings has the
same coefficient under j-weighted occupation and the instantaneous
Hamiltonian. The two integrands differ at every generic frequency. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1200000

def numberWeight (x : ℝ) := x * speed x
def hamiltonianWeight (x : ℝ) := (√(1+(2*x)^2)/4) * speed x
def numberArc (x : ℝ) := (-1/(1+(2*x)^2))/32
def energyArc (x : ℝ) := (x/√(1+(2*x)^2))/16

theorem denominator_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1+(2*y)^2) (8*x) x := by
  convert (((hasDerivAt_id' x).const_mul (2:ℝ)).pow 2).const_add 1 using 1
  ring

theorem number_deriv (x : ℝ) : HasDerivAt numberArc (numberWeight x) x := by
  have ht := ((hasDerivAt_const x (-1:ℝ)).div
    (denominator_deriv x) (by positivity)).div_const 32
  convert ht using 1
  unfold numberWeight speed tilt
  field_simp
  ring

theorem energy_deriv (x : ℝ) : HasDerivAt energyArc (hamiltonianWeight x) x := by
  have hs : 0 < 1+(2*x)^2 := by positivity
  have ht := ((hasDerivAt_id' x).div ((denominator_deriv x).sqrt hs.ne')
    (by positivity)).div_const 16
  convert ht using 1
  unfold hamiltonianWeight speed tilt
  have hq := Real.sq_sqrt hs.le
  have hp := Real.sqrt_pos.mpr hs
  generalize √(1+(2*x)^2) = r at *
  field_simp
  linear_combination (norm := ring) (16*r^2-16*(1+(2*x)^2)^2+16*(1+(2*x)^2))*hq

theorem denom_top : Tendsto (fun x : ℝ => 1+(2*x)^2) atTop atTop := by
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
    ((tendsto_pow_atTop (n:=2) (by decide)).comp ht)

theorem number_limit : Tendsto numberArc atTop (𝓝 0) := by
  simpa [numberArc] using (denom_top.const_div_atTop (-1)).div_const 32

theorem energy_limit : Tendsto energyArc atTop (𝓝 (1/32)) := by
  have ht : Tendsto (fun x : ℝ => 1+(2*x)^2) atTop atTop := denom_top
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.const_div_atTop 1)).sqrt
  have hm := hh.div_const 32
  rw [sub_zero,Real.sqrt_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [energyArc, show (1:ℝ)-1/(1+(2*x)^2) = (2*x)^2/(1+(2*x)^2) by field_simp;ring,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (by positivity)]
  ring

theorem number_price : (∫ x in Ioi 0, numberWeight x) = 1/32 := by
  have hc := (number_deriv 0).continuousAt.continuousWithinAt (s:=Ici 0)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun x _ => number_deriv x)
    (fun x hx => mul_nonneg (le_of_lt hx) (sq_nonneg _)) number_limit
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x _ => number_deriv x) hi number_limit]
  norm_num [numberArc]

theorem energy_price : (∫ x in Ioi 0, hamiltonianWeight x) = 1/32 := by
  have hc := (energy_deriv 0).continuousAt.continuousWithinAt (s:=Ici 0)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (fun x _ => energy_deriv x)
    (fun x _ => by unfold hamiltonianWeight speed;positivity) energy_limit
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x _ => energy_deriv x) hi energy_limit]
  norm_num [energyArc]

end ModularTime.Gowdy.Follow
