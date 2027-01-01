import SliceLinearLimitGain

/-! # Arbitrarily small residuals at a fixed conformal separation -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

/-- For a fixed pair, the inverse gain is still optimal at arbitrarily
small tolerances. The device is chosen before the number of readings,
the particular readings and the nonzero value of h. -/
theorem small_errors (f : Frame) (hc : 0 < c) (hne : c ≠ 1)
    {M : ℝ} (hM : 0 < M) {C : ℝ} (hC : C < ((1-c⁻¹)^2*M)⁻¹) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ D : Device Bool,
      C*δ < ‖D.effect false * D.effect true‖ ∧
      ∀ d : Finset (Test (family f hc)), (∀ T ∈ d, |response T| ≤ M) →
        ∀ i₀ h, Accurate d D i₀ h δ := by
  let g := (1-c⁻¹)^2*M
  have hg : 0 < g := mul_pos (gain_pos hne) hM
  have ht : Tendsto (fun δ : ℝ => g⁻¹*(1-δ/g)) (𝓝[>] 0) (𝓝 g⁻¹) := by
    have hh : ContinuousAt (fun δ : ℝ => g⁻¹*(1-δ/g)) 0 := by fun_prop
    simpa only [zero_div,sub_zero,mul_one] using
      (hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [ht.eventually (lt_mem_nhds hC),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hg)] with δ hδ hp hu
  change 0 < δ at hp
  change δ < g at hu
  change C < g⁻¹*(1-δ/g) at hδ
  have ha : 0 ≤ δ/g := (div_pos hp hg).le
  have hb : δ/g ≤ 1 := (div_le_one hg).mpr hu.le
  refine ⟨coin ha hb,?_,?_⟩
  · rw [coin_overlap]
    exact (mul_lt_mul_of_pos_right hδ hp).trans_eq (by rw [div_eq_mul_inv]; ring)
  · intro d hd i₀ h
    apply accurate_of_bound
    intro T hT
    rw [coin_overlap]
    calc
      _ ≤ g * (δ/g * (1-δ/g)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd T hT) (sq_nonneg _)) (mul_nonneg ha (sub_nonneg.mpr hb))
      _ ≤ g * (δ/g) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right ha (sub_le_self _ ha)) hg.le
      _ = δ := mul_div_cancel₀ _ hg.ne'

theorem no_superlinear (f : Frame) (hc : 0 < c) (hne : c ≠ 1)
    {M : ℝ} (hM : 0 < M) {φ : ℝ → ℝ}
    (hφ : Tendsto (fun δ => φ δ / δ) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ D : Device Bool,
      φ δ < ‖D.effect false * D.effect true‖ ∧
      ∀ d : Finset (Test (family f hc)), (∀ T ∈ d, |response T| ≤ M) →
        ∀ i₀ h, Accurate d D i₀ h δ := by
  have hg := inv_pos.mpr (mul_pos (gain_pos hne) hM)
  filter_upwards [small_errors f hc hne hM (half_lt_self hg),
    hφ.eventually (gt_mem_nhds (half_pos hg)),self_mem_nhdsWithin] with δ hδ hu hp
  obtain ⟨D,hd,ha⟩ := hδ
  exact ⟨D,((div_lt_iff₀ (show 0 < δ from hp)).mp hu).trans hd,ha⟩

#print axioms small_errors
#print axioms no_superlinear
end ADM.Slice.Accuracy.Limit
