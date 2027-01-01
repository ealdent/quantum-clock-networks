import SliceSpectrum

/-! # No regularity of the derivative is required -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open scoped Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {Y V : Op E} {t r a : ℝ}
  {x w : E}

/-- A differentiable curve with zero velocity almost everywhere is
constant. No continuity of the derivative, or bound on its exceptional
values, is required. Differentiability everywhere on the interval matters. -/
theorem fixed_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f v : ℝ → F} {a b r t : ℝ} (hd : ∀ s ∈ Icc a b, HasDerivAt f (v s) s)
    (hz : ∀ᵐ s ∂volume.restrict (Ioo a b), v s = 0)
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) : f r = f t := by
  have hs : uIcc t r ⊆ Icc a b := uIcc_subset_Icc ht hr
  have he : v =ᵐ[volume.restrict (uIoc t r)] (fun _ => 0) := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a:=a) (b:=b))] at hz
    exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hs) hz
  have hi : IntervalIntegrable v volume t r := (intervalIntegrable_const).congr_ae he.symm
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s h => hd s (hs h)) hi,
    intervalIntegral.integral_congr_ae (ae_restrict_iff' measurableSet_Ioc |>.mp he)]
  simp
#print axioms fixed_ae

end ADM.Slice
