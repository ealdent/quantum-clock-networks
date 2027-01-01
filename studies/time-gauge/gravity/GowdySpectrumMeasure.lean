import GowdySpectrumProjection

/-!
# Actual Borel laws of the diagonal observables

The measure is a sum of point masses on energy readings. Degenerate
values coalesce automatically. We prove the Born rule, the exact second
moment domain, and the operator moments.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*}

open MeasureTheory
open scoped ENNReal Function

namespace Coordinates
variable (b : HilbertBasis ι ℂ E) (eig : ι → ℝ)

def spectral (S : Set ℝ) := band b (eig ⁻¹' S)

theorem spectral_union {κ : Type*} (S : κ → Set ℝ) (hd : Pairwise (Disjoint on S)) (x : E) :
    HasSum (fun k => spectral b eig (S k) x) (spectral b eig (⋃ k, S k) x) := by
  unfold spectral
  rw [Set.preimage_iUnion]
  exact band_union b _ (fun i j h => Disjoint.preimage _ (hd h)) x

def law (x : E) : Measure ℝ :=
  Measure.sum fun i => (ENNReal.ofReal (‖⟪b i,x⟫_ℂ‖^2)) • Measure.dirac (eig i)

theorem born (x : E) {S : Set ℝ} (hS : MeasurableSet S) :
    law b eig x S = ENNReal.ofReal (‖spectral b eig S x‖^2) := by
  have he := band_norm b (eig ⁻¹' S) x
  rw [law,Measure.sum_apply _ hS,spectral,←he.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg _ he.summable]
  · refine tsum_congr fun i => ?_
    rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
    by_cases hi : eig i ∈ S <;> simp [hi]
  · intro i
    by_cases hi : eig i ∈ S <;> simp [hi]

theorem probability {x : E} (hx : ‖x‖ = 1) : IsProbabilityMeasure (law b eig x) := by
  constructor
  rw [born _ _ _ MeasurableSet.univ,spectral,Set.preimage_univ,band_univ,hx]
  simp

omit [CompleteSpace E]

theorem integrable_iff (x : E) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (law b eig x) ↔ Summable (fun i => ‖⟪b i,x⟫_ℂ‖^2 * ‖f (eig i)‖) := by
  rw [Integrable,and_iff_right hf.aestronglyMeasurable,hasFiniteIntegral_iff_norm,
    law,lintegral_sum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  constructor
  · intro he
    have e := ENNReal.summable_toNNReal_of_tsum_ne_top he.ne
    rw [← NNReal.summable_coe] at e
    exact e.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  · exact fun h => h.tsum_ofReal_lt_top

theorem integral (x : E) {f : ℝ → ℝ} (hf : Continuous f)
    (h : Summable (fun i => ‖⟪b i,x⟫_ℂ‖^2 * ‖f (eig i)‖)) :
    ∫ r, f r ∂law b eig x = ∑' i, ‖⟪b i,x⟫_ℂ‖^2 * f (eig i) := by
  have he := (integrable_iff b eig x hf).mpr h
  rw [law,integral_sum_measure he]
  refine tsum_congr fun i => ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

#print axioms spectral_union
#print axioms born
#print axioms probability
#print axioms integrable_iff
#print axioms integral
end Coordinates
end ADM.Gowdy.Operator.Spectrum
