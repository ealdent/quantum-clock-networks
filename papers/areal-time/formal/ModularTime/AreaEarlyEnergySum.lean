import ModularTime.AreaEarlyEnergyMesh

/-! Two-sided bounds at finite area and the limit of the full
discrete mode sum. There is no truncation or interchange assumption. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology MeasureTheory
set_option maxHeartbeats 1300000

def continuum := (eulerMascheroniConstant+log 2)/8

theorem continuum_pos : 0 < continuum := by
  have hh := euler_pos
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  unfold continuum
  positivity

variable {t : ℝ}

theorem shifted_density :
    (∫ x in Ioi (0:ℝ), density (x+t)) = ∫ x in Ioi t, density x := by
  have he (x : ℝ) :
      (Ioi 0).indicator (fun u => density (u+t)) x = (Ioi t).indicator density (x+t) := by
    simp only [indicator,mem_Ioi,lt_add_iff_pos_left]
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator (s:=Ioi t) measurableSet_Ioi]
  simp_rw [he,integral_add_right_eq_self]

theorem mesh_bracket (ht : 0 < t) :
    (continuum-energyPrimitive t)/(1+2*t) ≤ vacuumSum t ∧
    vacuumSum t ≤ (1+2*t)*continuum := by
  have hi := mesh_energy_int ht
  rw [vacuumSum,(energy_series ht).tsum_eq]
  constructor
  · have hj : IntegrableOn (fun x => density (x+t)) (Ioi (0:ℝ)) := by
      apply (hi.const_mul (1+2*t)).mono'
        (density_measurable.comp (measurable_id.add_const t)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      rw [Function.comp_apply,id_eq,norm_eq_abs,abs_of_nonneg (density_nonneg (add_pos hx ht))]
      exact (mesh_dominates ht hx).2
    have hb := integral_mono_ae hj (hi.const_mul (1+2*t))
      ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
        (fun x hx => (mesh_dominates ht hx).2))
    have hd (x : ℝ) (hx : x ∈ Ici t) := energy_deriv x (ht.trans_le hx)
    rw [integral_const_mul,shifted_density,integral_Ioi_of_hasDerivAt_of_tendsto' hd
      (energy_continuum.1.mono_set (Ioi_subset_Ioi ht.le)) energy_final] at hb
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hb
  have hu := integral_mono_ae hi (energy_continuum.1.const_mul (1+2*t))
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioi).mono
      (fun x hx => (mesh_dominates ht hx).1))
  rw [integral_const_mul,energy_continuum.2] at hu
  exact hu

theorem discrete_limit : Tendsto vacuumSum (𝓝[>] 0) (𝓝 continuum) := by
  have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc := (continuousWithinAt_Ioi_iff_Ici.mpr energy_initial).tendsto
  rw [energy_zero] at hc
  have hm := (hx.const_mul 2).const_add 1
  have hl := (hc.const_sub continuum).div hm (by norm_num)
  have hu := hm.mul_const continuum
  simp only [mul_zero,add_zero,sub_zero,div_one,one_mul] at hl hu
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hp.mono fun _ h => (mesh_bracket h).1)
    (hp.mono fun _ h => (mesh_bracket h).2)

end ModularTime.Gowdy.Early
