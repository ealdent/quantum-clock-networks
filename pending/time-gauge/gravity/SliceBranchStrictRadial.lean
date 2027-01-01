import TorusChargeTightRadial

/-! # Strict radial tests on the full product Fock representation -/
noncomputable section
namespace ADM.Slice.Branch
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace
open Quantum
open Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1250000

namespace Strict

/-- Every one-mode cylinder about zero has positive product Gaussian measure. -/
theorem cylinder_pos (i : AllMode) {s : Set ℂ} (hm : MeasurableSet s)
    (hs : s ∈ 𝓝 (0:ℂ)) :
    0 < law AllMode ((fun z : Labels => z i) ⁻¹' s) := by
  rw [← Measure.map_apply (measurable_pi_apply i) hm,coordinate]
  have he : (volume : Measure ℂ) ≪ plane := by
    refine withDensity_absolutelyContinuous' ?_ ?_
    · apply Measurable.aemeasurable
      unfold density
      fun_prop
    exact ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (density_pos z)).ne'
  exact pos_of_ne_zero fun hn => (Measure.measure_pos_of_mem_nhds volume hs).ne' (he hn)

private theorem coord_nonzero (i : AllMode) : ∀ᵐ z ∂law AllMode, z i ≠ 0 := by
  rw [ae_iff]
  simp only [not_ne_iff]
  change law AllMode ((fun z : Labels => z i) ⁻¹' {(0 : ℂ)}) = 0
  rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),coordinate]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton _)

/-- Only finitely many coordinates enter each occupation monomial. -/
theorem basis_positive (μ : AllOcc) :
    ∀ᵐ z ∂law AllMode, 0 < Packet.Charge.density μ z := by
  have hm : ∀ᵐ z ∂law AllMode, Bargmann.mono μ z ≠ 0 := by
    induction μ using Multiset.induction_on with
    | empty => exact ae_of_all _ fun _ => one_ne_zero
    | cons i ν ih =>
      filter_upwards [coord_nonzero i,ih] with z hi hz
      rw [Bargmann.mono_cons]
      exact mul_ne_zero hi hz
  have hF : 0 < factorials μ := Finset.prod_pos fun _ _ => by positivity
  filter_upwards [hm] with z hz
  apply sq_pos_of_pos
  rw [norm_pos_iff,coeff]
  exact div_ne_zero hz (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hF).ne')

/-- No nonzero vector can avoid a positive-measure radial event. This holds
also for infinite occupation support and with no number moment condition. -/
theorem radial_strict {f : Labels → ℝ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ C) (hi : ∀ w : AllMode → ℝ, AntiWick.Invariant w f)
    (hn : ∀ z, 0 ≤ f z) (hp : 0 < law AllMode (Function.support f))
    {v : Space} (hv : v ≠ 0) : 0 < (⟪v,operator f hf hb v⟫_ℂ).re := by
  have hμ (μ : AllOcc) : 0 < ∫ z, f z * Packet.Charge.density μ z ∂law AllMode := by
    apply (integral_pos_iff_support_of_nonneg
      (fun z => mul_nonneg (hn z) (sq_nonneg _)) (Packet.Charge.integrable_test hf hb μ)).mpr
    refine hp.trans_le (measure_mono_ae ?_)
    filter_upwards [basis_positive μ] with z hz
    exact fun h => mul_ne_zero h hz.ne'
  obtain ⟨μ,hm⟩ : ∃ μ, v μ ≠ 0 := by
    by_contra! h
    exact hv (lp.ext (funext h))
  have hs := Packet.Charge.radial_mixture hf hb hi v
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_pos (fun ν => mul_nonneg (sq_nonneg _) (hμ ν).le) μ
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hm)) (hμ μ))

/-- A radial minorant of the gap to either endpoint suffices. -/
theorem strict_of_gap {f g : Labels → ℝ} {C K : ℝ} (hf : Measurable f)
    (hb : ∀ z, |f z| ≤ C) (hi : ∀ w : AllMode → ℝ, AntiWick.Invariant w f)
    (hn : ∀ z, 0 ≤ f z) (hp : 0 < law AllMode (Function.support f))
    (hg : Measurable g) (hk : ∀ z, |g z| ≤ K) (hgap : ∀ z, |g z| + f z ≤ 1)
    {v : Space} (hv : v ≠ 0) : |(⟪v,operator g hg hk v⟫_ℂ).re| < ‖v‖^2 := by
  have h := radial_strict hf hb hi hn hp hv
  rw [AntiWick.Infinite.diagonal,Complex.ofReal_re] at h ⊢
  have hg' := diagonal_integrable _ hg hk v
  have hf' := diagonal_integrable _ hf hb v
  have hm : Integrable (fun z => ‖analyze AllMode v z‖^2) (law AllMode) := by
    simpa only [one_mul] using diagonal_integrable (fun _ => 1) measurable_const
      (C:=1) (fun _ => by simp) v
  rw [← Real.norm_eq_abs,← resolution_sq v]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) ?_
  refine lt_of_lt_of_le (lt_add_of_pos_right _ h) ?_
  rw [← integral_add hg'.norm hf']
  refine integral_mono (hg'.norm.add hf') hm fun z => ?_
  simp only [norm_mul,Real.norm_eq_abs,abs_sq]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (hgap z) (sq_nonneg ‖analyze AllMode v z‖)

/-- Every nonzero state sees a one-mode disk, even if the other coordinates
are unrestricted and the detector itself has no rotation symmetry. -/
theorem strict_of_disk {g : Labels → ℝ} (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (i : AllMode) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (hc : ∀ z, ‖z i‖ < r → |g z| + δ ≤ 1) {v : Space} (hv : v ≠ 0) :
    |(⟪v,operator g hg hb v⟫_ℂ).re| < ‖v‖^2 := by
  let f : Labels → ℝ := fun z => if ‖z i‖ < r then δ else 0
  refine strict_of_gap (f:=f) (C:=δ) ?_ ?_ ?_ ?_ ?_ hg hb ?_ hv
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply i).norm measurable_const)
      measurable_const measurable_const
  · intro z
    unfold f
    split <;> simp [abs_of_pos hd,hd.le]
  · intro w t z
    simp only [f,AntiWick.turn,norm_mul,Bargmann.phase_norm,one_mul]
  · intro z
    unfold f
    split <;> first | exact le_rfl | exact hd.le
  · refine lt_of_lt_of_le (cylinder_pos i Metric.isOpen_ball.measurableSet
      (Metric.ball_mem_nhds (0:ℂ) hr)) (measure_mono ?_)
    intro z hz
    have h : ‖z i‖ < r := by simpa [Metric.mem_ball] using hz
    exact show f z ≠ 0 by simp [f,h,hd.ne']
  · intro z
    unfold f
    split
    · exact hc z ‹_›
    · rw [add_zero]
      exact hb z

#print axioms strict_of_disk
#print axioms strict_of_gap
#print axioms cylinder_pos
#print axioms basis_positive
#print axioms radial_strict
end Strict
end ADM.Slice.Branch
