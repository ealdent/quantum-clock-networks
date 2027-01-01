import SliceHardyBoostApprox
import SliceDirectObservableBase

/-! # A sharp finite tag measurement on the translation space -/
noncomputable section
namespace ADM.Slice.Cell
open Filter Set MeasureTheory Pair Shift
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

private def gate (K : Set ℝ) : ℝ → ℂ := K.indicator (fun _ => 1)

private theorem gate_meas {K : Set ℝ} (hK : MeasurableSet K) :
    Measurable (gate K) := measurable_const.indicator hK

private theorem gate_bound (K : Set ℝ) : ∀ᵐ r ∂(volume : Measure ℝ), ‖gate K r‖ ≤ 1 :=
  .of_forall fun r => by by_cases h : r ∈ K <;> simp [gate,h]

private theorem tag_meas {tag : ℝ → ι} (hm : Measurable tag) (i : ι) :
    MeasurableSet {r | tag r = i} := hm (measurableSet_singleton i)

/-- The full position-space tag projection. No regularity of bin boundaries. -/
def proj (tag : ℝ → ι) (hm : Measurable tag) (i : ι) : Op H :=
  Quantum.Sharp.multiply (gate {r | tag r = i}) (gate_meas (tag_meas hm i)) (gate_bound _)

theorem proj_ae (tag : ℝ → ι) (hm : Measurable tag) (i : ι) (ψ : H) :
    ⇑(proj tag hm i ψ) =ᵐ[volume] {r | tag r = i}.indicator (⇑ψ) := by
  filter_upwards [Quantum.Sharp.multiply_ae (gate {r | tag r = i})
    (gate_meas (tag_meas hm i)) (gate_bound _) ψ] with r hr
  rw [proj,hr]
  by_cases h : tag r = i <;> simp [gate,h]

theorem proj_mul [DecidableEq ι] (tag : ℝ → ι) (hm : Measurable tag) (i j : ι) :
    proj tag hm i * proj tag hm j = if i = j then proj tag hm i else 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [proj_ae tag hm i (proj tag hm j ψ),proj_ae tag hm j ψ,proj_ae tag hm i ψ,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with r h₁ h₂ h₃ hz
  rw [h₁]
  by_cases hi : tag r = i
  · rw [indicator_of_mem (show r ∈ {y | tag y = i} from hi),h₂]
    by_cases hij : i = j
    · rw [if_pos hij,h₃]
      exact congrArg (fun k : ι => {y | tag y = k}.indicator (⇑ψ) r) hij.symm
    rw [if_neg hij,ContinuousLinearMap.zero_apply,hz]
    exact indicator_of_notMem (show r ∉ {y | tag y = j} from fun he => hij (hi.symm.trans he)) _
  rw [indicator_of_notMem (show r ∉ {y | tag y = i} from hi)]
  split
  · rw [h₃,indicator_of_notMem (show r ∉ {y | tag y = i} from hi)]
  rw [ContinuousLinearMap.zero_apply,hz]
  rfl

variable {tag : ℝ → ι}

def event (hm : Measurable tag) (s : Finset ι) : Op H := ∑ i ∈ s, proj tag hm i

theorem event_ae (hm : Measurable tag) (s : Finset ι) (ψ : H) :
    ⇑(event hm s ψ) =ᵐ[volume] {r | tag r ∈ s}.indicator (⇑ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards with r
    simp [event]
  | @insert i s hi ih =>
    rw [show event hm (insert i s) = proj tag hm i + event hm s from Finset.sum_insert hi,
      ContinuousLinearMap.add_apply]
    filter_upwards [Lp.coeFn_add (proj tag hm i ψ) (event hm s ψ),proj_ae tag hm i ψ,ih]
      with r hr hp hs
    rw [hr,Pi.add_apply,hp,hs]
    by_cases h : tag r = i
    · simp [h,hi]
    by_cases hk : tag r ∈ s <;> simp [h,hk]

theorem sum_proj [Fintype ι] (tag : ℝ → ι) (hm : Measurable tag) :
    ∑ i, proj tag hm i = 1 := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [ContinuousLinearMap.one_apply]
  apply Lp.ext
  simpa only [Finset.mem_univ,setOf_true,indicator_univ] using event_ae hm Finset.univ ψ

theorem proj_approx (tag : ℝ → ι) (hm : Measurable tag) (i : ι) :
    Hardy.Approx (compress Hardy.embed (proj tag hm i)) (proj tag hm i) :=
  Hardy.approx_compress (Quantum.Sharp.multiply_ae (gate {r | tag r = i})
    (gate_meas (tag_meas hm i)) (gate_bound _))

theorem proj_dirac (tag : ℝ → ι) (hm : Measurable tag) (i : ι)
    (b : Direct.Bundle) (S : Finset X) : Direct.Observable b S (proj tag hm i) :=
  Direct.observable_measurable b S _ (gate_meas (tag_meas hm i)) (gate_bound _)

#print axioms proj_ae
#print axioms proj_mul
#print axioms event_ae
#print axioms sum_proj
#print axioms proj_approx
#print axioms proj_dirac
end ADM.Slice.Cell
