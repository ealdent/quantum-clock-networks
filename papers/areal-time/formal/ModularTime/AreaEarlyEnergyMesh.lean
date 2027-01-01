import ModularTime.AreaEarlyAttenuation
import ModularTime.AreaEarlyMesh

/-! Uniform comparison of sampled and continuous ground energies.
The frequency factor is Lipschitz even at zero. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 1300000

def frequency (x : ℝ) := x*rate 1 x
def vacuumSum (t : ℝ) := ∑' j : ℕ, t*density ((↑j+1)*t)
def meshEnergy (t x : ℝ) := density (node t x)

variable {x y t : ℝ}

theorem frequency_sq (hx : 0 < x) : frequency x^2 = x^2+1/4 := by
  rw [frequency,mul_pow,rate_sq,q]
  field_simp

theorem frequency_near (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ x+t) (ht : 0 < t) :
    frequency y ≤ (1+2*t)*frequency x := by
  have hu := hx.trans_le hxy
  have hp : 0 < frequency x := mul_pos hx (rate_pos _ _)
  have hm : 1/2 ≤ frequency x :=
    le_of_sq_le_sq (by rw [frequency_sq hx];nlinarith only [sq_nonneg x]) hp.le
  have hn : x ≤ frequency x := le_mul_of_one_le_right hx.le (rate_one _ _)
  calc
    _ ≤ frequency x+t := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [frequency_sq hu,add_sq,frequency_sq hx]
      nlinarith only [pow_le_pow_left₀ hu.le hy 2,mul_le_mul_of_nonneg_right hn ht.le]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hm ht.le]

theorem density_near (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ x+t) (ht : 0 < t) :
    density y ≤ (1+2*t)*density x := by
  have hp : 0 < frequency x := mul_pos hx (rate_pos _ _)
  have hn := transported.nonnegative (hx.trans_le hxy)
  have he := gap_decreases (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans_le hxy)) hxy
  calc
    _ ≤ (1+2*t)*frequency x/2*transported.excess x :=
      mul_le_mul (div_le_div_of_nonneg_right (frequency_near hx hxy hy ht) (by norm_num))
        he hn (by positivity)
    _ = _ := by unfold density frequency;ring

theorem density_measurable : Measurable density := by
  have hp : Continuous power := continuous_iff_continuousAt.mpr
    (fun u => (power_deriv u).continuousAt)
  have hc : Continuous response := continuous_iff_continuousAt.mpr
    (fun u => (response_deriv u).continuousAt)
  have hd := slope_cont
  rw [funext density_eq]
  unfold oscillatorSum momPower posPower rate q
  fun_prop

theorem mesh_dominates (ht : 0 < t) (hx : 0 < x) :
    meshEnergy t x ≤ (1+2*t)*density x ∧ density (x+t) ≤ (1+2*t)*meshEnergy t x := by
  obtain ⟨h₁,h₂⟩ := node_near ht hx
  exact ⟨density_near hx h₁ h₂ ht,density_near (hx.trans_le h₁) h₂
    (add_le_add_right h₁ _) ht⟩

theorem mesh_energy_int (ht : 0 < t) : IntegrableOn (meshEnergy t) (Ioi 0) := by
  have hm : Measurable (meshEnergy t) := by
    apply density_measurable.comp
    have hc : Measurable (fun x : ℝ => ⌈x/t⌉₊) :=
      Nat.ceil_mono.measurable.comp (measurable_id.div_const t)
    exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hc).mul_const t
  apply (energy_continuum.1.const_mul (1+2*t)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  rw [meshEnergy,norm_eq_abs,abs_of_nonneg (density_nonneg (lt_of_lt_of_le hx (node_near ht hx).1))]
  exact (mesh_dominates ht hx).1

theorem energy_series (ht : 0 < t) :
    HasSum (fun j : ℕ => t*density ((↑j+1)*t))
      (∫ x in Ioi (0:ℝ), meshEnergy t x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ =>
    mul_nonneg ht.le (density_nonneg (by positivity)))]
  apply (intervalIntegral_tendsto_integral_Ioi 0 (mesh_energy_int ht)
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht)).congr'
  filter_upwards with n
  rw [intervalIntegral.integral_of_le (by positivity),← Finset.mul_sum]
  change _ = sample density t n
  rw [← stair_int ht,stair,
    setIntegral_indicator measurableSet_Iic,inter_comm,Iic_inter_Ioi]
  rfl

end ModularTime.Gowdy.Early
