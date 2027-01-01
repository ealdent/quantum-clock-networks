import SliceMean
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Local C¹ suffices on a compact spatial integration cell -/
noncomputable section
namespace ADM.Slice

open Filter MeasureTheory Set
open scoped Topology

variable {ι : Type*} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {U : Set ℝ} {t : ℝ}

section Partial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial time derivative in the fixed spatial chart. -/
def timeRate (F : ι → ℝ → X → E) (i : ι) (s : ℝ) (x : X) : E :=
  fderiv ℝ (Function.uncurry (F i)) (s, x) (1, 0)

private theorem timeRate_deriv {F : ι → ℝ → X → E} (ho : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (F i)) (U ×ˢ univ))
    (s : ℝ) (hs : s ∈ U) (i : ι) (x : X) :
    HasDerivAt (fun r => F i r x) (timeRate F i s x) s := by
  have hc : ContDiffAt ℝ 1 (Function.uncurry (F i)) (s, x) :=
    (hf i).contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)
  exact (hc.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

private theorem timeRate_continuous {F : ι → ℝ → X → E} (ho : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (F i)) (U ×ˢ univ)) (i : ι) :
    ContinuousOn (Function.uncurry (timeRate F i)) (U ×ˢ univ) :=
  ((hf i).continuousOn_fderiv_of_isOpen (ho.prod isOpen_univ) le_rfl).clm_apply continuousOn_const

omit [NormedSpace ℝ E] in
private theorem slice_continuous {F : ℝ → X → E}
    (hf : ContinuousOn (Function.uncurry F) (U ×ˢ univ)) (ht : t ∈ U) :
    Continuous (F t) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)

end Partial

/-- On a compact spatial cell (for instance a period cube), C¹ on an open time
strip supplies both integrability and the local dominating bound automatically. -/
theorem DenseReads.compact_mean {R : ι → ℝ → X → A} (h : DenseReads R t)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (I : Finset ι) {w : ι → ℝ → X → ℝ}
    (ho : IsOpen U) (ht : t ∈ U)
    (hr : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (R i)) (U ×ˢ univ))
    (hw : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (w i)) (U ×ˢ univ)) :
    HasDerivAt (weightedMean (μ.restrict K) I R w)
        (∫ x in K, weightedRate I R (timeRate R) w (timeRate w) t x ∂μ) t ∧
      Commute (weightedMean (μ.restrict K) I R w t)
        (deriv (weightedMean (μ.restrict K) I R w) t) := by
  have hc (s : ℝ) (hs : s ∈ U) : IntegrableOn (weightedRead I R w s) K μ := by
    have hs' : Continuous (weightedRead I R w s) :=
      continuous_finset_sum I fun i _ =>
        (slice_continuous (hw i).continuousOn hs).smul (slice_continuous (hr i).continuousOn hs)
    exact hs'.continuousOn.integrableOn_compact hK
  have hc' : ContinuousOn
      (Function.uncurry (weightedRate I R (timeRate R) w (timeRate w))) (U ×ˢ univ) := by
    exact continuousOn_finset_sum I fun i _ =>
      ((hw i).continuousOn.smul (timeRate_continuous ho hr i)).add
        ((timeRate_continuous ho hw i).smul (hr i).continuousOn)
  obtain ⟨ε, he, heU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ht)
  obtain ⟨B, hb⟩ := ((isCompact_closedBall t ε).prod hK).exists_bound_of_continuousOn
    (hc'.mono (prod_mono heU (subset_univ K)))
  have hsub : Metric.ball t ε ⊆ U := Metric.ball_subset_closedBall.trans heU
  refine h.mean_deriv (fun i => slice_continuous (hr i).continuousOn ht) he
    (fun s hs => timeRate_deriv ho hr s (hsub hs))
    (fun s hs => timeRate_deriv ho hw s (hsub hs)) ?_ (hc t ht) ?_
    (B := fun _ => B) ?_ ?_
  · filter_upwards [ho.mem_nhds ht] with s hs
    exact (hc s hs).aestronglyMeasurable
  · exact ((slice_continuous hc' ht).continuousOn.integrableOn_compact
      (μ := μ) hK).aestronglyMeasurable
  · exact integrableOn_const hK.measure_lt_top.ne
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => hb (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩

/-- A bounded-operator identification is needed only as a germ. In particular,
this tests a physical reading given independently of its geometric realization. -/
theorem DenseReads.operator_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {R : ι → ℝ → X → (E →L[ℂ] E)} (h : DenseReads R t)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K)
    (I : Finset ι) {w : ι → ℝ → X → ℝ}
    (ho : IsOpen U) (ht : t ∈ U)
    (hr : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (R i)) (U ×ˢ univ))
    (hw : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (w i)) (U ×ˢ univ))
    {Y : ℝ → (E →L[ℂ] E)} (hy : Y =ᶠ[𝓝 t] weightedMean (μ.restrict K) I R w) :
    DifferentiableAt ℝ Y t ∧ Commute (Y t) (deriv Y t) := by
  obtain ⟨hd, hc⟩ := h.compact_mean μ hK I ho ht hr hw
  refine ⟨(hd.congr_of_eventuallyEq hy).differentiableAt, ?_⟩
  rw [hy.self_of_nhds, hy.deriv_eq]
  exact hc

#print axioms DenseReads.compact_mean
#print axioms DenseReads.operator_mean

end ADM.Slice
