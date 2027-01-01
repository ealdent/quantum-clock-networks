import SliceContinuousRealizationDirectBase
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Moving the frame label after differentiating an L² section -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
open MeasureTheory Shift Direct
namespace Realization
namespace Integral

/-- Strong differentiation and a separate pointwise derivative of each
scalar representative agree almost everywhere. The exceptional set need
not work for every value of the finite difference parameter. -/
theorem derivative_ae {Y : ℝ → H} {W : ℝ → ℝ → ℂ} {v : H} {w : ℝ → ℂ}
    (hy : ∀ t, ⇑(Y t) =ᵐ[volume] fun r => W r t)
    (hd : HasDerivAt Y v 0) (hw : ∀ r, HasDerivAt (W r) (w r) 0) :
    ⇑v =ᵐ[volume] w := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  simp only [zero_add] at hd
  obtain ⟨t,ht,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hd).exists_seq_tendsto_ae'
  have hquot (s : ℝ) : ∀ᵐ r : ℝ ∂volume,
      (s⁻¹ • (Y s - Y 0)) r = s⁻¹ • (W r s - W r 0) := by
    filter_upwards [Lp.coeFn_smul s⁻¹ (Y s - Y 0),Lp.coeFn_sub (Y s) (Y 0),hy s,hy 0]
      with r hs hd ha hb
    rw [hs,Pi.smul_apply,hd,Pi.sub_apply,ha,hb]
  filter_upwards [hlim,ae_all_iff.mpr fun n => hquot (t n)] with r hr hn
  have hp := hasDerivAt_iff_tendsto_slope_zero.mp (hw r)
  simp only [zero_add] at hp
  exact tendsto_nhds_unique hr ((hp.comp ht).congr' (Eventually.of_forall fun n => (hn n).symm))

/-- Equality for all labels outside one common null set, using continuity
of the scalar derivatives in that label for each representative. -/
theorem common_ae {Ω : Type} [TopologicalSpace Ω] [TopologicalSpace.SeparableSpace Ω]
    [Nonempty Ω] {f g : ℝ → Ω → ℂ} (hf : ∀ r, Continuous (f r))
    (hg : ∀ r, Continuous (g r)) (he : ∀ ξ, ∀ᵐ r ∂(volume : Measure ℝ), f r ξ = g r ξ) :
    ∀ᵐ r ∂(volume : Measure ℝ), f r = g r := by
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq Ω
  filter_upwards [ae_all_iff.mpr (fun n => he (s n))] with r hr
  exact hs.equalizer (hf r) (hg r) (funext hr)

#print axioms derivative_ae
#print axioms common_ae
end Integral
end Realization
end ADM.Slice.ContinuousMeter
