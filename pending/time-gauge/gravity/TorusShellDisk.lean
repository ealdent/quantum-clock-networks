import TorusPacket

/-! # The centered complex Gaussian disk and radial order -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open MeasureTheory.Measure Real

def disk (r : ℝ) := Metric.closedBall (0:ℂ) r
theorem disk_meas (r : ℝ) : MeasurableSet (disk r) := measurableSet_closedBall

@[simp] theorem mem_disk (z : ℂ) (r : ℝ) : z ∈ disk r ↔ ‖z‖ ≤ r := by
  simp [disk,Metric.mem_closedBall]

private theorem radial_cdf {r : ℝ} (hr : 0 ≤ r) :
    (∫ t : ℝ in Ioi 0, (Iic r).indicator (fun u => u * Real.exp (-u^2) / π) t) =
      (1 - Real.exp (-r^2)) / (2 * π) := by
  rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,← intervalIntegral.integral_of_le hr]
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-u^2) / (2 * π))
      (x * Real.exp (-x^2) / π) x := by
    convert (((((hasDerivAt_id' x).pow 2).neg).exp).neg.div_const (2 * π)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun u : ℝ => u * Real.exp (-u^2) / π)).intervalIntegrable _ _)]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,neg_zero,Real.exp_zero]
  ring

theorem disk_mass {r : ℝ} (hr : 0 ≤ r) : plane.real (disk r) = 1 - Real.exp (-r^2) := by
  rw [measureReal_def,plane_apply,ENNReal.toReal_ofReal
    (integral_nonneg (fun z => (density_pos z).le)),← integral_indicator (disk_meas r),
    ← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have h := setIntegral_prod_mul ((Iic r).indicator (fun u : ℝ => u * Real.exp (-u^2) / π))
    (fun _ : ℝ => (1:ℝ)) (s:=Ioi 0) (t:=Ioo (-π) π) (μ:=volume) (ν:=volume)
  simp only [mul_one,← volume_eq_prod,radial_cdf hr,integral_const,measureReal_restrict_apply
    MeasurableSet.univ,Set.univ_inter,volume_real_Ioo_of_le (show -π ≤ π by linarith [Real.pi_pos]),
    smul_eq_mul] at h
  rw [show 1 - Real.exp (-r^2) =
    (1 - Real.exp (-r^2)) / (2 * π) * (π - -π) by field_simp; ring,← h]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun t ht => ?_
  simp only [indicator,density,mem_disk,Complex.norm_polarCoord_symm,smul_eq_mul,
    abs_of_pos (show 0 < t.1 from ht.1),mem_Iic]
  split <;> ring

theorem on_disk {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : Continuous f) (r : ℝ) : IntegrableOn f (disk r) plane :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)

#print axioms disk_mass

theorem radial_order {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (m : ℕ) :
    (∫ z in disk r, ‖z‖^m ∂plane) * plane.real (disk R) ≤
    (∫ z in disk R, ‖z‖^m ∂plane) * plane.real (disk r) := by
  let g : ℂ → ℝ := fun z => ‖z‖^m - r^m
  have hi (a : ℝ) : IntegrableOn g (disk a) plane :=
    on_disk (by unfold g; fun_prop) a
  have h0 : (∫ z in disk r, g z ∂plane) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem (μ:=plane) (disk_meas r)] with z hz
    exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg z) ((mem_disk _ _).mp hz) m)
  have h1 : (∫ z in disk r, g z ∂plane) ≤ ∫ z in disk R, g z ∂plane := by
    rw [← integral_indicator (disk_meas r),← integral_indicator (disk_meas R)]
    refine integral_mono ((hi r).integrable_indicator (disk_meas r))
      ((hi R).integrable_indicator (disk_meas R)) (fun z => ?_)
    by_cases hz : z ∈ disk r
    · rw [indicator_of_mem hz,indicator_of_mem
        ((mem_disk _ _).mpr (((mem_disk _ _).mp hz).trans hrR))]
    rw [indicator_of_notMem hz]
    by_cases hR : z ∈ disk R
    · rw [indicator_of_mem hR]
      exact sub_nonneg.mpr (pow_le_pow_left₀ hr (le_of_not_ge (mt (mem_disk _ _).mpr hz)) m)
    rw [indicator_of_notMem hR]
  have h2 := mul_le_mul_of_nonpos_left
    (measureReal_mono (μ:=plane) (show disk r ⊆ disk R from Metric.closedBall_subset_closedBall hrR)) h0
  have h3 := h2.trans (mul_le_mul_of_nonneg_right h1 measureReal_nonneg)
  have dec (a : ℝ) : (∫ z in disk a, g z ∂plane) =
      (∫ z in disk a, ‖z‖^m ∂plane) - plane.real (disk a) * r^m := by
    unfold g
    rw [integral_sub (on_disk (by fun_prop) a) (integrable_const _),setIntegral_const,smul_eq_mul]
  rw [dec r,dec R] at h3
  linarith

#print axioms radial_order

end ADM.Quantum.AntiWick.Infinite.Shell
