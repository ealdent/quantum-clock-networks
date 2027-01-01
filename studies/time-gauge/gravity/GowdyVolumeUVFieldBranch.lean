import GowdyVolumeUVFieldBranchBase
import GowdyVolumeUVFieldCont
import GowdyBinaryKernel

/-! # Disintegration of the field record over histories

The conditional measures have mass equal to the squared norm of the
individual fibre. This accounts for the history density without division
at a vanishing fibre.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open MeasureTheory Set
open scoped ENNReal Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem measurable_fiber (X : Book) : Measurable (fun b : ℝ => law b (X b)) := by
  refine Binary.measurable_record_of_prefix ?_
  intro N S
  have hc : StronglyMeasurable (fun b : ℝ => (b, X b)) :=
    stronglyMeasurable_id.prodMk (Lp.stronglyMeasurable X)
  exact ((continuous_law_finite N S).comp_stronglyMeasurable hc).measurable

private theorem bind_prefix (X : Book) (N : ℕ) (S : Finset (Fin N → Bool)) :
    ((volume : Measure ℝ).bind (fun b => law b (X b))) {ω | Bits.prefix N ω ∈ S} =
      Binary.recordLaw meter X {ω | Bits.prefix N ω ∈ S} := by
  have hpos : ∀ᵐ b : ℝ, 0 ≤ (instrument b N).mass (X b) S := by
    refine ae_of_all _ fun b => ?_
    rw [← law_finite]
    exact measureReal_nonneg
  trans ENNReal.ofReal ((Binary.recordLaw meter X).real {ω | Bits.prefix N ω ∈ S})
  · rw [Measure.bind_apply (Bits.cylinder_measurable N S) (measurable_fiber X).aemeasurable,
      Binary.record_mass meter_comm, meter_mass,
      ofReal_integral_eq_lintegral_ofReal (integrable_mass N S X) hpos]
    refine lintegral_congr_ae (ae_of_all _ fun b => ?_)
    dsimp only
    rw [← law_finite, ofReal_measureReal (measure_ne_top _ _)]
  · exact ofReal_measureReal (measure_ne_top _ _)

theorem disintegrate (X : Book) :
    Binary.recordLaw meter X = (volume : Measure ℝ).bind (fun b => law b (X b)) := by
  have hu := bind_prefix X 0 Finset.univ
  simp only [Finset.mem_univ, setOf_true] at hu
  haveI : IsFiniteMeasure ((volume : Measure ℝ).bind (fun b => law b (X b))) := by
    constructor
    rw [hu]
    exact measure_lt_top _ _
  apply Binary.record_ext
  intro N S
  exact congrArg ENNReal.toReal (bind_prefix X N S).symm

#print axioms measurable_fiber
#print axioms disintegrate

end ADM.Gowdy.VolumeUV.Field
