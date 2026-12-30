import TorusReversalBase

/-! # Momentum reversal preserves the Gaussian label law -/
noncomputable section
namespace ADM.Quantum.Reversal
open MeasureTheory
open AntiWick.Infinite

/-- Conjugation preserves the radial one-mode law, and the traveling sign swap
permutes the identical factors of the full product. -/
theorem law_tau : MeasurePreserving tau (law AllMode) (law AllMode) := by
  have hplane : plane.map Complex.conjLIE = plane := by
    ext s hs
    rw [Measure.map_apply Complex.conjLIE.continuous.measurable hs, plane_apply, plane_apply]
    apply congrArg ENNReal.ofReal
    simpa only [density, LinearIsometryEquiv.norm_map] using
      Complex.conjLIE.measurePreserving.setIntegral_preimage_emb
        Complex.conjLIE.toMeasurableEquiv.measurableEmbedding density s
  have hconj : MeasurePreserving (fun (z : AllMode → ℂ) i => Complex.conjLIE (z i))
      (law AllMode) (law AllMode) := by
    have hm (_ : AllMode) : Measurable (Complex.conjLIE : ℂ → ℂ) :=
      Complex.conjLIE.continuous.measurable
    refine ⟨measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
    unfold law
    rw [Measure.infinitePi_map_pi _ hm]
    congr 1
    funext i
    exact hplane
  exact hconj.comp (marginal swap.toEmbedding)

#print axioms law_tau

end ADM.Quantum.Reversal
