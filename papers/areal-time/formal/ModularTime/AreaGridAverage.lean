import ModularTime.AreaGridKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate a family of lower bounds for the centered grid. Radii
are truncated below one, so no regularity of the angle law is needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set
set_option maxHeartbeats 1000000

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ} {K : ℝ → ℝ → ℝ} {B C : ℝ}

theorem kernel_product (hf : Measurable f) (hK : Measurable (Function.uncurry K))
    (hc : ∀ r ∈ Ioc (0:ℝ) B, ∀ t, |K r t| ≤ C) :
    Integrable (Function.uncurry (fun r x => K r (f x)))
      ((volume.restrict (Ioc 0 B)).prod μ) := by
  have hm : Measurable (Function.uncurry (fun r x => K r (f x))) :=
    hK.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  apply Integrable.of_bound hm.aestronglyMeasurable C
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  rw [norm_eq_abs]
  exact hc _ hp _

theorem integrate_grid {m : ℕ} [NeZero m] (hf : Measurable f)
    (hK : Measurable (Function.uncurry K))
    (hc : ∀ r ∈ Ioc (0:ℝ) B, ∀ t, |K r t| ≤ C)
    (hb : ∀ r ∈ Ioc (0:ℝ) B, (∫ j, K r (center m j.val) ∂uniform m) ≤ ∫ x, K r (f x) ∂μ) :
    (∫ j, ∫ r in Ioc 0 B, K r (center m j.val) ∂volume ∂uniform m) ≤
      ∫ x, ∫ r in Ioc 0 B, K r (f x) ∂volume ∂μ := by
  have h1 := kernel_product (μ := uniform m) (f := fun j => center m j.val)
    (measurable_of_finite _) hK hc
  have h2 := kernel_product (μ := μ) hf hK hc
  rw [← integral_integral_swap h1,← integral_integral_swap h2]
  exact setIntegral_mono_on h1.integral_prod_left h2.integral_prod_left measurableSet_Ioc hb

theorem primitive {g g' : ℝ → ℝ} (hB : 0 ≤ B)
    (hd : ∀ x ∈ Icc (0:ℝ) B, HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (Icc (0:ℝ) B)) :
    (∫ x in Ioc 0 B, g' x) = g B - g 0 := by
  rw [← intervalIntegral.integral_of_le hB]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rw [uIcc_of_le hB]; exact hd)
    (hc.intervalIntegrable_of_Icc hB)

end ModularTime.Gowdy.HistoryReader.Grid
