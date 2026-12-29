import HJSqueezeBoxes

/-! # A density on the entire sequence space

All unnormalized finite likelihoods increase with the finite set of
observations. Their supremum gives the exact density after normalization,
as soon as the finite normalizing products are uniformly bounded.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace ADM.Quantum.HJ.Sample.Squeeze
set_option maxHeartbeats 620000

def normalizer (r : ℕ → ℝ) : ℝ≥0∞ := ⨆ s, prefixMass r s

def fullWeight (r : ℕ → ℝ) (x : ℕ → ℝ) : ℝ≥0∞ := ⨆ s, prefixWeight r s x

def likelihood (r : ℕ → ℝ) (x : ℕ → ℝ) : ℝ≥0∞ := (normalizer r)⁻¹ * fullWeight r x

theorem one_le_normalizer (r : ℕ → ℝ) : 1 ≤ normalizer r :=
  le_iSup_of_le ∅ (by simp [prefixMass])

theorem one_le_fullWeight (r : ℕ → ℝ) (x : ℕ → ℝ) : 1 ≤ fullWeight r x :=
  le_iSup_of_le ∅ (by simp [prefixWeight])

theorem measurable_fullWeight (r : ℕ → ℝ) : Measurable (fullWeight r) :=
  Measurable.iSup (measurable_prefix r)

theorem measurable_likelihood (r : ℕ → ℝ) : Measurable (likelihood r) :=
  measurable_const.mul (measurable_fullWeight r)

variable {r : ℕ → ℝ} {t : Finset ℕ} {S : ℕ → Set ℝ}

theorem full_box (hr : ∀ i, 1 ≤ r i) (hS : ∀ i ∈ t, MeasurableSet (S i)) :
    (∫⁻ x in Set.pi (t : Set ℕ) S, fullWeight r x ∂noise) =
      normalizer r * ∏ i ∈ t, gaussianReal 0 ⟨(r i)^2,sq_nonneg _⟩ (S i) := by
  have hd : Directed (· ≤ ·) (prefixWeight r) :=
    fun s u => ⟨s ∪ u, prefix_mono hr Finset.subset_union_left,
      prefix_mono hr Finset.subset_union_right⟩
  unfold fullWeight normalizer
  rw [lintegral_iSup_directed_of_measurable (measurable_prefix r) hd, ENNReal.iSup_mul]
  apply le_antisymm
  · refine iSup_le fun s => le_iSup_of_le (s ∪ t) ?_
    rw [← prefix_box hr Finset.subset_union_right hS]
    exact lintegral_mono (prefix_mono hr Finset.subset_union_left)
  · refine iSup_le fun s => le_iSup_of_le (s ∪ t) ?_
    rw [prefix_box hr Finset.subset_union_right hS]
    exact mul_le_mul_of_nonneg_right (prefixMass_mono hr Finset.subset_union_left) (zero_le _)

/-- Equality of measures on the full product sigma algebra, obtained
from the normalized box integrals by uniqueness of infinite products. -/
theorem law_density (hr : ∀ i, 1 ≤ r i) (hb : normalizer r ≠ ∞) :
    law r = noise.withDensity (likelihood r) := by
  rw [law_product]
  symm
  apply Measure.eq_infinitePi
  intro t S hS
  have hx : MeasurableSet (Set.pi (t : Set ℕ) S) := .pi t.countable_toSet hS
  have hn : normalizer r ≠ 0 := (zero_lt_one.trans_le (one_le_normalizer r)).ne'
  rw [withDensity_apply _ hx]
  unfold likelihood
  rw [lintegral_const_mul _ (measurable_fullWeight _), full_box hr hS, ← mul_assoc,
    ENNReal.inv_mul_cancel hn hb, one_mul]

theorem dominated (hr : ∀ i, 1 ≤ r i) (hb : normalizer r ≠ ∞) :
    (normalizer r)⁻¹ • noise ≤ law r := by
  rw [law_density hr hb, ← withDensity_const]
  apply withDensity_mono
  refine ae_of_all _ fun x => ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_fullWeight r x) (show 0 ≤ (normalizer r)⁻¹ from zero_le _)

theorem equivalent (hr : ∀ i, 1 ≤ r i) (hb : normalizer r ≠ ∞) :
    law r ≪ noise ∧ noise ≪ law r := by
  rw [law_density hr hb]
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (measurable_likelihood _).aemeasurable (ae_of_all _ fun x => ?_)⟩
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hb)
    (zero_lt_one.trans_le (one_le_fullWeight r x)).ne'

#print axioms one_le_normalizer
#print axioms one_le_fullWeight
#print axioms measurable_likelihood
#print axioms full_box
#print axioms law_density
#print axioms dominated
#print axioms equivalent
end ADM.Quantum.HJ.Sample.Squeeze
