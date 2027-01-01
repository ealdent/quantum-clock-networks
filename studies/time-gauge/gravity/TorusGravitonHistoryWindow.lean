import TorusGravitonHistoryBase

/-! # Uniform sampling is a second input, separate from group averaging -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}


/-- Normalized Lebesgue sampling of relative log scale. -/
def uniform (a : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*a))⁻¹ • (volume.restrict (Icc (-a) a))

theorem uniform_apply (a : ℝ) {V : Set ℝ} (hV : MeasurableSet V) :
    uniform a V = (ENNReal.ofReal (2*a))⁻¹ * volume (V ∩ Icc (-a) a) := by
  rw [uniform,Measure.smul_apply,Measure.restrict_apply hV]
  rfl

theorem uniform_prob (ha : 0 < a) : IsProbabilityMeasure (uniform a) where
  measure_univ := by
    rw [uniform_apply a MeasurableSet.univ,univ_inter,Real.volume_Icc,
      show a - -a = 2*a by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top

theorem uniform_window (a : ℝ) : ∀ᵐ t ∂uniform a, |t| ≤ a := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact abs_le.mpr ht

instance uniform_diffuse (a : ℝ) : NoAtoms (uniform a) := by
  constructor
  intro t
  rw [uniform_apply a (measurableSet_singleton t)]
  have hz : volume ({t} ∩ Icc (-a) a) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton _)
  rw [hz,mul_zero]

theorem uniform_real (ha : 0 < a) {l r : ℝ} (hl : -a ≤ l) (hr : r ≤ a) (h : l ≤ r) :
    (uniform a).real (Icc l r) = (r-l)/(2*a) := by
  rw [Measure.real_def,uniform_apply a measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc hl hr),Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h),div_eq_inv_mul]

#print axioms uniform_prob
#print axioms uniform_window
#print axioms uniform_diffuse
#print axioms uniform_real

end ADM.Quantum.Osgood.Pair.History
