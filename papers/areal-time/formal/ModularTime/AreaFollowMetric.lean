import ModularTime.AreaEarlyRiemann

/-! Integrated squared speed of the tilted oscillator ground.
The right mesh has step t, not log t. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1250000

def tilt (x : ℝ) := 1/(2*(1+(2*x)^2))
def speed (x : ℝ) := tilt x ^ 2
def arc (x : ℝ) := (arctan (2*x)+(2*x)/(1+(2*x)^2))/16

theorem tilt_pos (x : ℝ) : 0 < tilt x := by unfold tilt;positivity
theorem tilt_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : tilt y ≤ tilt x := by
  have ht : (2*x)^2 ≤ (2*y)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  exact one_div_le_one_div_of_le (by positivity : 0 < 2*(1+(2*x)^2))
    (by linarith)

theorem arc_deriv (x : ℝ) : HasDerivAt arc (speed x) x := by
  have he := (hasDerivAt_id' x).const_mul (2:ℝ)
  have hd : HasDerivAt (fun y : ℝ => 1+(2*y)^2) (8*x) x := by
    convert (he.pow 2).const_add 1 using 1
    ring
  have ht := (he.arctan.add (he.div hd (by positivity))).div_const 16
  convert ht using 1
  unfold speed tilt
  field_simp
  ring

theorem arc_limit : Tendsto arc atTop (𝓝 (π/32)) := by
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp ht
  have h2 : Tendsto (fun x : ℝ => 2*x/(1+(2*x)^2)) atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℝ => (2*x)⁻¹+2*x) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ ht
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact le_add_of_nonneg_left (by positivity)
    refine (hb.const_div_atTop 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  convert (h1.add h2).div_const 16 using 2
  ring

theorem metric_int :
    IntegrableOn speed (Ioi 0) ∧ (∫ x in Ioi 0, speed x) = π/32 := by
  have h0 := (arc_deriv 0).continuousAt.continuousWithinAt (s:=Ici 0)
  have hi := integrableOn_Ioi_deriv_of_nonneg h0 (fun x _ => arc_deriv x)
    (fun x _ => sq_nonneg _) arc_limit
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto h0 (fun x _ => arc_deriv x) hi arc_limit]
  simp [arc]

theorem metric_envelope : Early.Envelope speed speed := by
  have h : Continuous speed := by
    unfold speed tilt
    exact (continuous_const.div (by fun_prop) (fun _ => by positivity)).pow 2
  refine ⟨h.measurable,fun x _ => h.continuousAt,metric_int.1,?_⟩
  intro x y hx hy
  unfold speed
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg (tilt y))]
  exact pow_le_pow_left₀ (tilt_pos y).le (tilt_anti hx.le hy) 2

theorem metric_limit {t : ℕ → ℝ} {N : ℕ → ℕ} (hp : ∀ k, 0 < t k)
    (ht : Tendsto t atTop (𝓝 0)) (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop atTop) :
    Tendsto (fun k => Early.sample speed (t k) (N k)) atTop (𝓝 (π/32)) := by
  rw [← metric_int.2]
  exact Early.mesh_full metric_envelope hp ht hn

end ModularTime.Gowdy.Follow
