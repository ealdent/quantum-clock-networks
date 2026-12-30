import VolumeLawADM

/-! # Smooth gauges concentrate a normalized first-circle marginal
Every finite member is a diffeomorphism. The limiting collapse at the
chosen angle need not be a diffeomorphism and is never applied as one.
-/
noncomputable section
namespace ADM.VolumeLaw
open TorusSpace Quantum MeasureTheory Real Set Filter
open scoped Topology
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 225000

def depth (n : ℕ) := 1 - 1 / ((n:ℝ) + 1)

theorem depth_valid (n : ℕ) : |depth n| < 1 := by
  have h : 0 < (n:ℝ)+1 := by positivity
  have h₁ : 1/((n:ℝ)+1) ≤ 1 := (div_le_iff₀ h).mpr (by simp)
  rw [depth,abs_lt]
  constructor
  · linarith
  · exact sub_lt_self _ (by positivity)

theorem depth_limit : Tendsto depth atTop (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem collapse {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    Tendsto (fun n => boost (depth n) x) atTop (𝓝 0) := by
  have hh : x/2 ∈ Ioo (-(π/2)) (π/2) := by
    constructor <;> linarith [hx.1,hx.2]
  have hpos := cos_pos_of_mem_Ioo hh
  have he : 1 + cos x = 2*cos (x/2)^2 := by
    have h := cos_two_mul (x/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hc : 0 < 1 + cos x := by rw [he]; positivity
  have ht : tilt 1 x = tan (x/2) := by
    rw [tilt,one_mul,one_mul,he,tan_eq_sin_div_cos]
    have h := sin_two_mul (x/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    rw [h]
    field_simp
  have hb : boost 1 x = 0 := by
    rw [boost,ht,arctan_tan hh.1 hh.2]
    ring
  have hs : ContinuousAt (fun u => boost u x) 1 := by
    have hk : ContinuousAt (fun u => tilt u x) 1 :=
      (continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by
          change 1 + 1*cos x ≠ 0
          rw [one_mul]
          exact hc.ne')
    exact continuousAt_const.sub (continuousAt_const.mul (continuous_arctan.continuousAt.comp hk))
  rw [← hb]
  exact hs.tendsto.comp depth_limit

theorem collapse_angle (a : ℝ) {x : ℝ} (h : x ∈ Ioo (a-π) (a-π+2*π)) :
    Tendsto (fun n => angle (depth n) a x) atTop (𝓝 a) := by
  have hx : x-a ∈ Ioo (-π) π := by constructor <;> linarith [h.1,h.2]
  simpa only [add_zero] using (tendsto_const_nhds (x:=a)).add (collapse hx)

theorem avg_cut (f : R) (a : ℝ) :
    avg f = (∫ x in Ioo (a-π) (a-π+2*π), marginal f x) / (2*π)^3 := by
  rw [avg_marginal,← periodic_integral (marginal_continuous f) (marginal_period f) (a-π),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right two_pi_pos.le),
    restrict_Ioo_eq_restrict_Ioc]

theorem marginal_limit (f : R) (a : ℝ) {r : ℝ → ℝ} (hr : Continuous r)
    {K : ℝ} (hb : ∀ x, ‖r x‖ ≤ K) :
    Tendsto (fun n => ∫ x in Ioo (a-π) (a-π+2*π),
        r (angle (depth n) a x) * marginal f x)
      atTop (𝓝 (∫ x in Ioo (a-π) (a-π+2*π), r a * marginal f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => K * ‖marginal f x‖)
  · intro n
    exact ((hr.comp (angle_smooth (depth_valid n) a).continuous).mul
      (marginal_continuous f)).aestronglyMeasurable
  · exact (continuous_const.mul (marginal_continuous f).norm).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact ((hr.tendsto a).comp (collapse_angle a hx)).mul tendsto_const_nhds

theorem concentration (z : Q) (a : ℝ) (f : R) {r : ℝ → ℝ} (hr : Continuous r)
    {K : ℝ} (hb : ∀ x, ‖r x‖ ≤ K) (he : ∀ x, eval x f = r (x 0)) :
    Tendsto (fun n => (normalized (pushConfig (depth_valid n) a z)).read f)
      atTop (𝓝 (r a)) := by
  have e (n : ℕ) : (normalized (pushConfig (depth_valid n) a z)).read f =
      (∫ x in Ioo (a-π) (a-π+2*π), r (angle (depth n) a x) * marginal (g z).v x)
        / (2*π)^3 / avg (g z).v := by
    rw [push_read,normalized_read,avg_cut _ a]
    simp_rw [marginal_axis (pull (depth_valid n) a f) (g z).v (fun x => r (angle (depth n) a x))
      (fun p => by rw [pull_eval,he,move_first])]
  have h := ((marginal_limit (g z).v a hr hb).div_const ((2*π)^3)).div_const (avg (g z).v)
  rw [integral_const_mul,mul_div_assoc,← avg_cut _ a,mul_div_cancel_right₀ _ (positive_total z).ne'] at h
  simp_rw [e]
  exact h

#print axioms collapse
#print axioms marginal_limit
#print axioms concentration
end ADM.VolumeLaw
