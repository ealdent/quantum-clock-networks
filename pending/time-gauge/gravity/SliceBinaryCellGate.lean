import SliceBinaryCellMove

/-! # Exactly the trivial measurable gates survive compression as projections -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

/-- Multiplication by the indicator of a measurable outcome set. -/
structure Gate (K : Set ℝ) (P : Op H) : Prop where
  measurable : MeasurableSet K
  acts : ∀ x : H, ⇑(P x) =ᵐ[volume] K.indicator (⇑x)

namespace Gate

variable {K : Set ℝ} {P : Op H} (g : Gate K P)
include g

theorem self : IsSelfAdjoint P := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.acts x,g.acts y] with r hx hy
  rw [hx,hy]
  by_cases h : r ∈ K <;> simp [h]

theorem idem : P * P = P := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [g.acts (P x),g.acts x] with r h k
  rw [h]
  by_cases hm : r ∈ K
  · rw [indicator_of_mem hm]
  rw [indicator_of_notMem hm,k,indicator_of_notMem hm]

theorem zero_iff : P = 0 ↔ volume K = 0 := by
  constructor
  · intro h
    have hn : ∀ᵐ r ∂volume, r ∉ K := by
      filter_upwards [g.acts Gowdy.Weyl.vacuum,Gowdy.Weyl.vacuum_ne,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hv hz hK
      rw [h,ContinuousLinearMap.zero_apply,hz,indicator_of_mem hK] at hr
      exact hv hr.symm
    simpa only [ae_iff,not_not,setOf_mem_eq] using hn
  intro h
  have hn : ∀ᵐ r ∂volume, r ∉ K := by simpa only [ae_iff,not_not,setOf_mem_eq] using h
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.zero_apply]
  apply Lp.ext
  filter_upwards [g.acts x,hn,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r hr hk hz
  rw [hr,hz,indicator_of_notMem hk]
  rfl

theorem one_iff : P = 1 ↔ volume Kᶜ = 0 := by
  constructor
  · intro h
    have hn : ∀ᵐ r ∂volume, r ∈ K := by
      filter_upwards [g.acts Gowdy.Weyl.vacuum,Gowdy.Weyl.vacuum_ne] with r hr hv
      by_contra hK
      rw [h,ContinuousLinearMap.one_apply,indicator_of_notMem hK] at hr
      exact hv hr
    exact ae_iff.mp hn
  intro h
  have hn : ∀ᵐ r ∂volume, r ∈ K := ae_iff.mpr h
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.one_apply]
  apply Lp.ext
  filter_upwards [g.acts x,hn] with r hr hk
  rw [hr,indicator_of_mem hk]

theorem symbol (x : H) :
    ⇑(P x) =ᵐ[volume] fun r => K.indicator (fun _ => (1:ℂ)) r * x r := by
  filter_upwards [g.acts x] with r hr
  rw [hr]
  by_cases h : r ∈ K <;> simp [h]

theorem nonconstant (h₀ : P ≠ 0) (h₁ : P ≠ 1) :
    ¬ ∃ c : ℂ, ∀ᵐ r ∂volume, K.indicator (fun _ => (1:ℂ)) r = c := by
  rintro ⟨c,h⟩
  by_cases hc : c = 0
  · apply h₀
    apply g.zero_iff.mpr
    have hn : ∀ᵐ r ∂volume, r ∉ K := by
      filter_upwards [h] with r hr hk
      rw [indicator_of_mem hk,hc] at hr
      exact one_ne_zero hr
    simpa only [ae_iff,not_not,setOf_mem_eq] using hn
  apply h₁
  apply g.one_iff.mpr
  apply ae_iff.mp
  filter_upwards [h] with r hr
  by_contra hk
  rw [indicator_of_notMem hk] at hr
  exact hc hr.symm

theorem unsharp (h₀ : P ≠ 0) (h₁ : P ≠ 1) :
    compress embed P - compress embed P * compress embed P ≠ 0 := by
  have hh := leaks (measurable_const.indicator g.measurable)
    g.self g.symbol (g.nonconstant h₀ h₁)
  rw [intrinsic,sq,sq,g.idem] at hh
  exact norm_pos_iff.mp hh

theorem unsharp_iff :
    compress embed P - compress embed P * compress embed P ≠ 0 ↔
    0 < volume K ∧ 0 < volume Kᶜ := by
  simp only [pos_iff_ne_zero,ne_eq,← g.zero_iff,← g.one_iff]
  constructor
  · intro h
    constructor
    · rintro rfl
      simp at h
    rintro rfl
    simp [compress_id] at h
  exact fun ⟨h₀,h₁⟩ => g.unsharp h₀ h₁

theorem moving (h₀ : P ≠ 0) (h₁ : P ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
      c * s ≤ ‖compress embed P * compress embed (move P s) -
        compress embed (move P s) * compress embed P‖ :=
  noncentral (measurable_const.indicator g.measurable) g.self g.symbol (g.nonconstant h₀ h₁)

end Gate

#print axioms Gate.zero_iff
#print axioms Gate.one_iff
#print axioms Gate.unsharp
#print axioms Gate.unsharp_iff
#print axioms Gate.moving
end ADM.Slice.BinaryCell
