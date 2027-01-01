import SliceLorentzBasis

/-! # Pullback of a varying ambient form along a varying immersion -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open scoped ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1700000

theorem induced_smooth {g : ℝ → Metric} {p : ℝ × Jet}
    (hg : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => g y.1 y.2.1) p) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Jet => Lorentz.induced (g y.1) y.2) p := by
  have hD : ContDiffAt ℝ ∞ (fun y : ℝ × Jet => y.2.2) p := contDiffAt_snd.snd
  exact (((ContinuousLinearMap.compL ℝ X V ℝ).flip.contDiff.contDiffAt).comp
    p hD).clm_comp (hg.clm_comp hD)

#print axioms induced_smooth
end ADM.Slice.ContinuousMeter.EinsteinBand
