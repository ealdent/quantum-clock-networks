import HJSqueezeFactor
import Mathlib.Probability.Independence.Integration

/-! # The finite density integrated on any smaller coordinate box -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace ADM.Quantum.HJ.Sample.Squeeze
set_option maxHeartbeats 620000

def prefixWeight (r : ℕ → ℝ) (s : Finset ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∏ i ∈ s, weight (r i) (x i)

def prefixMass (r : ℕ → ℝ) (s : Finset ℕ) : ℝ≥0∞ :=
  ∏ i ∈ s, ENNReal.ofReal (r i)

theorem measurable_prefix (r : ℕ → ℝ) (s : Finset ℕ) : Measurable (prefixWeight r s) :=
  s.measurable_fun_prod (fun i _ => (measurable_weight _).comp (measurable_pi_apply i))

variable {r : ℕ → ℝ} {s t : Finset ℕ} {S : ℕ → Set ℝ}

theorem prefix_mono (hr : ∀ i, 1 ≤ r i) : Monotone (prefixWeight r) :=
  fun _ _ h x => Finset.prod_le_prod_of_subset_of_one_le' h (fun i _ _ => one_le_weight (hr i) (x i))

theorem prefixMass_mono (hr : ∀ i, 1 ≤ r i) : Monotone (prefixMass r) := by
  intro u v h
  refine Finset.prod_le_prod_of_subset_of_one_le' h fun i _ _ => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (hr i)

private def window (t : Finset ℕ) (S : ℕ → Set ℝ) (i : ℕ) : Set ℝ :=
  if i ∈ t then S i else Set.univ

private theorem indicator_product (r : ℕ → ℝ) (h : t ⊆ s) (S : ℕ → Set ℝ) (x : ℕ → ℝ) :
    (Set.pi (t : Set ℕ) S).indicator (prefixWeight r s) x =
      ∏ i ∈ s, (window t S i).indicator (weight (r i)) (x i) := by
  by_cases hx : x ∈ Set.pi (t : Set ℕ) S
  · rw [Set.indicator_of_mem hx]
    apply Finset.prod_congr rfl
    intro i _
    symm
    apply Set.indicator_of_mem
    by_cases hi : i ∈ t
    · simpa only [window, if_pos hi] using hx i hi
    · simp [window, hi]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hx
    obtain ⟨i, hi, e⟩ := hx
    symm
    apply Finset.prod_eq_zero (h hi)
    rw [window, if_pos hi, Set.indicator_of_notMem e]

private theorem coordinate_integral {R : ℝ} (hR : 1 ≤ R) {U : Set ℝ}
    (hU : MeasurableSet U) (i : ℕ) :
    (∫⁻ x, U.indicator (weight R) (x i) ∂noise) =
      ENNReal.ofReal R * gaussianReal 0 ⟨R^2,sq_nonneg _⟩ U := by
  rw [← lintegral_map ((measurable_weight R).indicator hU) (measurable_pi_apply i),
    noise_eval, lintegral_indicator hU, ← withDensity_apply _ hU, weighted_coordinate hR,
    Measure.smul_apply, smul_eq_mul]

/-- On a box involving coordinates t, every prefix containing t has
the same normalized mass as the full scaled law. -/
theorem prefix_box (hr : ∀ i, 1 ≤ r i) (h : t ⊆ s) (hS : ∀ i ∈ t, MeasurableSet (S i)) :
    (∫⁻ x in Set.pi (t : Set ℕ) S, prefixWeight r s x ∂noise) =
      prefixMass r s * ∏ i ∈ t, gaussianReal 0 ⟨(r i)^2,sq_nonneg _⟩ (S i) := by
  let F i := (window t S i).indicator (weight (r i))
  have hU (i : ℕ) : MeasurableSet (window t S i) := by
    by_cases hi : i ∈ t
    · simpa only [window, if_pos hi] using hS i hi
    · simp [window, hi]
  have hF (i : ℕ) : Measurable (F i) := (measurable_weight _).indicator (hU i)
  have hx : MeasurableSet (Set.pi (t : Set ℕ) S) := .pi t.countable_toSet hS
  rw [← lintegral_indicator hx]
  simp_rw [indicator_product r h S]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun i (x : ℕ → ℝ) => F i (x i)) (noise_independent.comp F hF)
    (fun i => (hF i).comp (measurable_pi_apply i))]
  simp only [F]
  simp_rw [coordinate_integral (hr _) (hU _)]
  rw [Finset.prod_mul_distrib, prefixMass]
  congr 1
  let G i := gaussianReal 0 ⟨(r i)^2,sq_nonneg _⟩ (window t S i)
  have hg : ∏ i ∈ t, G i = ∏ i ∈ s, G i :=
    Finset.prod_subset h (fun i _ hi => by simp [G, window, hi])
  rw [← hg]
  exact Finset.prod_congr rfl fun i hi => by simp [G, window, hi]

#print axioms measurable_prefix
#print axioms prefix_mono
#print axioms prefixMass_mono
#print axioms prefix_box
end ADM.Quantum.HJ.Sample.Squeeze
