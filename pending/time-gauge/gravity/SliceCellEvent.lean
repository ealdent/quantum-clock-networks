import SliceCellBase

/-! # Coarse events, localization and full-space observable laws -/
noncomputable section
namespace ADM.Slice.Cell
open Filter Set MeasureTheory Pair Shift
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

variable {tag : ℝ → ι} {K : Set ℝ} {ψ : H}

@[simp] theorem event_singleton (hm : Measurable tag) (i : ι) :
    event hm {i} = proj tag hm i := Finset.sum_singleton _ _

theorem event_fix (hm : Measurable tag) (s : Finset ι)
    (hψ : Supported K ψ) (htag : ∀ r ∈ K, tag r ∈ s) :
    event hm s ψ = ψ := by
  apply Lp.ext
  filter_upwards [event_ae hm s ψ,hψ] with r hr hs
  rw [hr]
  by_cases h : tag r ∈ s
  · exact indicator_of_mem (show r ∈ {r | tag r ∈ s} from h) _
  rw [indicator_of_notMem (show r ∉ {r | tag r ∈ s} from h),hs (fun h' => h (htag r h'))]

theorem event_kill (hm : Measurable tag) (s : Finset ι)
    (hψ : Supported K ψ) (htag : ∀ r ∈ K, tag r ∉ s) :
    event hm s ψ = 0 := by
  apply Lp.ext
  filter_upwards [event_ae hm s ψ,hψ,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with r hr hs hz
  rw [hr,hz]
  by_cases h : tag r ∈ s
  · rw [indicator_of_mem (show r ∈ {r | tag r ∈ s} from h),hs (fun h' => htag r h' h)]
    rfl
  exact indicator_of_notMem (show r ∉ {r | tag r ∈ s} from h) _

theorem event_idem (hm : Measurable tag) (s : Finset ι) :
    event hm s * event hm s = event hm s := by
  apply ContinuousLinearMap.ext
  intro ξ
  rw [ContinuousLinearMap.mul_apply]
  apply event_fix (K := {r | tag r ∈ s}) hm s _ (fun _ h => h)
  filter_upwards [event_ae hm s ξ] with r hr hs
  rw [hr,indicator_of_notMem (show r ∉ {r | tag r ∈ s} from hs)]

theorem event_self (hm : Measurable tag) (s : Finset ι) :
    IsSelfAdjoint (event hm s) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪event hm s x,y⟫_ℂ = ⟪x,event hm s y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [event_ae hm s x,event_ae hm s y] with r hx hy
  rw [hx,hy]
  by_cases h : tag r ∈ s <;> simp [h]

theorem event_norm (hm : Measurable tag) (s : Finset ι) : ‖event hm s‖ ≤ 1 := by
  apply (event hm s).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [event_ae hm s x] with r hr
  rw [hr]
  by_cases h : tag r ∈ s <;> simp [h]

theorem event_approx (hm : Measurable tag) (s : Finset ι) :
    Hardy.Approx (compress Hardy.embed (event hm s)) (event hm s) := by
  rw [event,map_sum]
  exact Hardy.Approx.sum s (fun i _ => proj_approx tag hm i)

theorem event_dirac (hm : Measurable tag) (s : Finset ι) (b : Direct.Bundle) (S : Finset X) :
    Direct.Observable b S (event hm s) := by
  apply Direct.observable_of_ae (f := {r | tag r ∈ s}.indicator (fun _ => 1))
  intro x
  filter_upwards [event_ae hm s x] with r hr
  rw [hr]
  by_cases h : tag r ∈ s <;> simp [h]

theorem proj_self (tag : ℝ → ι) (hm : Measurable tag) (i : ι) :
    IsSelfAdjoint (proj tag hm i) := by
  rw [← event_singleton hm i]
  exact event_self hm _

theorem proj_norm (tag : ℝ → ι) (hm : Measurable tag) (i : ι) :
    ‖proj tag hm i‖ ≤ 1 := by
  rw [← event_singleton hm i]
  exact event_norm hm _

#print axioms event_fix
#print axioms event_kill
#print axioms event_idem
#print axioms event_self
#print axioms event_norm
#print axioms event_approx
#print axioms event_dirac
#print axioms proj_self
#print axioms proj_norm
end ADM.Slice.Cell
