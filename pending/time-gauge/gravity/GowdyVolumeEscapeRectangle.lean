import GowdyVolumeCurrent

/-! # Fubini estimate for a continuous current on a finite rectangle -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Set

/-- Each column carries at most M, while every row carries at least m. -/
theorem rectangle {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a b l r m M : ℝ} (hab : a ≤ b) (hlr : l ≤ r)
    (hrow : ∀ t ∈ Icc a b, m ≤ ∫ c in l..r, F t c)
    (hcol : ∀ c ∈ Icc l r, (∫ t in a..b, F t c) ≤ M) :
    (b-a) * m ≤ (r-l) * M := by
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hr : (∫ _ in Ioc a b, m) ≤ ∫ t in Ioc a b, ∫ c in Ioc l r, F t c := by
    refine setIntegral_mono_on continuous_const.integrableOn_Ioc
      hi.integral_prod_left measurableSet_Ioc fun t ht => ?_
    rw [← intervalIntegral.integral_of_le hlr]
    exact hrow t (Ioc_subset_Icc_self ht)
  have hc : (∫ c in Ioc l r, ∫ t in Ioc a b, F t c) ≤ ∫ _ in Ioc l r, M := by
    refine setIntegral_mono_on hi.integral_prod_right continuous_const.integrableOn_Ioc
      measurableSet_Ioc fun c h => ?_
    rw [← intervalIntegral.integral_of_le hab]
    exact hcol c (Ioc_subset_Icc_self h)
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul] at hr
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hlr),smul_eq_mul] at hc
  exact hr.trans ((integral_integral_swap hi).le.trans hc)

#print axioms rectangle

end ADM.Gowdy.VolumeEscape
