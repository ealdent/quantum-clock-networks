import SliceLinearLimitSharp

/-! # No uniform stability modulus across nearly coincident geometries -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

/-- The same misclassified binary measurement passes the entire family
of tests of bounded original response at every Planck scale. -/
theorem near (hf : f.dom.Nonempty) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ c : ℝ in 𝓝[>] 1, ∃ hc : 0 < c,
      Function.Injective (Label (family f hc)) ∧
      (∀ i₀ h, h ≠ 0 → ¬Ensemble.Exact (family f hc) i₀ fair.effect h) ∧
      ∀ d : Finset (Test (family f hc)), (∀ T ∈ d, |response T| ≤ M) →
        ∀ i₀ h, Accurate d fair i₀ h δ := by
  have ht : Tendsto (fun c : ℝ => (1-c⁻¹)^2*M*(1/4)) (𝓝[>] 1) (𝓝 0) := by
    have hh : ContinuousAt (fun c : ℝ => (1-c⁻¹)^2*M*(1/4)) 1 := by
      fun_prop (disch := norm_num)
    simpa using (hh.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with c hc hx
  change 1 < c at hc
  change (1-c⁻¹)^2*M*(1/4) < δ at hx
  have h₀ := zero_lt_one.trans hc
  refine ⟨h₀,labels h₀ hc.ne' hf,fun i₀ _ h => fair_not_exact h₀ hc.ne' hf i₀ h,?_⟩
  intro d hd i₀ h
  apply accurate_of_bound
  intro T hT
  rw [fair_overlap]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd T hT) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 1/4)) hx.le

/-- The number of tests and the family itself may be chosen after seeing
the two geometries. Any modulus tending to zero still fails uniformly. -/
theorem no_modulus (hf : f.dom.Nonempty) (M : ℝ) {φ : ℝ → ℝ}
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ c : ℝ in 𝓝[>] 1, ∃ hc : 0 < c,
      Function.Injective (Label (family f hc)) ∧
      φ δ < ‖fair.effect false * fair.effect true‖ ∧
      ∀ d : Finset (Test (family f hc)), (∀ T ∈ d, |response T| ≤ M) →
        ∀ i₀ h, Accurate d fair i₀ h δ := by
  filter_upwards [self_mem_nhdsWithin,hφ.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))] with δ hδ ht
  filter_upwards [near hf M (show 0 < δ from hδ)] with c hc
  obtain ⟨hc,hi,_,hb⟩ := hc
  exact ⟨hc,hi,by rw [fair_overlap]; exact ht,hb⟩

theorem no_holder (hf : f.dom.Nonempty) (M C : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ c : ℝ in 𝓝[>] 1, ∃ hc : 0 < c,
      Function.Injective (Label (family f hc)) ∧
      C * δ^α < ‖fair.effect false * fair.effect true‖ ∧
      ∀ d : Finset (Test (family f hc)), (∀ T ∈ d, |response T| ≤ M) →
        ∀ i₀ h, Accurate d fair i₀ h δ := by
  apply no_modulus (φ:=fun δ => C * δ^α) hf M
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Real.zero_rpow hα.ne',mul_zero] using
    (ht.rpow_const (Or.inr hα.le)).const_mul C

/-- Not only the exact overlap conclusion but also uniform proximity to
any exact solution on this fiber fails. The obstruction is at least 1/2. -/
theorem exact_distance (hc : 0 < c) (hne : c ≠ 1) (hf : f.dom.Nonempty)
    {P : Bool → Op fair.H} (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re) (ht : ∑ i, P i = 1) {i₀ : Bool} {h : ℝ}
    (hh : h ≠ 0) (he : Ensemble.Exact (family f hc) i₀ P h) (i : Bool) :
    1/2 ≤ ‖P i - fair.effect i‖ := by
  have hq := (Cone.sharp_iff ha hp ht hh (labels hc hne hf)).mp he
  apply fair_distance
  rw [hq,if_pos rfl]

#print axioms near
#print axioms no_modulus
#print axioms no_holder
#print axioms exact_distance
end ADM.Slice.Accuracy.Limit
