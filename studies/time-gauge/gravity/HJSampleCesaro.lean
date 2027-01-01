import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted quadratic readout from a single sequence

The comparison below is deterministic. Once the mean square of a noise
sequence tends to one, the same sequence works for every admissible scale.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace ADM.Quantum.HJ.Sample

def mean (f : ℕ → ℝ) (N : ℕ) : ℝ := (∑ n ∈ range N, f n) / (N : ℝ)

/-- An eventual inequality contributes at most one fixed prefix correction to the sums. -/
private lemma mean_compare {f g : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ C : ℝ, ∀ᶠ N in atTop, mean f N ≤ mean g N + C / N := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  refine ⟨∑ n ∈ range k, (f n - g n), eventually_atTop.2 ⟨k, ?_⟩⟩
  intro N hN
  have hsub : (range N).filter (fun n => n < k) = range k := by
    ext n
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hn => ⟨lt_of_lt_of_le hn hN, hn⟩⟩
  have he (n : ℕ) : f n ≤ g n + if n < k then f n - g n else 0 := by
    split
    · linarith
    · rw [add_zero]
      exact hk n (by omega)
  have hs := sum_le_sum (s := range N) (fun n _ => he n)
  rw [sum_add_distrib, ← sum_filter, hsub] at hs
  unfold mean
  rw [← add_div]
  exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)

/-- A convergent multiplier passes through the Cesàro mean of a nonnegative
sequence whose means converge to one. No bound on individual samples is needed. -/
theorem weighted_mean {u a : ℕ → ℝ} {L : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hm : Tendsto (mean u) atTop (𝓝 1))
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (mean fun n => a n * u n) atTop (𝓝 L) := by
  have hc (c : ℝ) : Tendsto (mean fun n => c * u n) atTop (𝓝 c) := by
    unfold mean at hm ⊢
    simpa only [← mul_sum, mul_div_assoc, mul_one] using hm.const_mul c
  have hd (C : ℝ) : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c, hbc, hcL⟩ := exists_between hb
    obtain ⟨C, hC⟩ := mean_compare (f := fun n => c * u n) (g := fun n => a n * u n)
      ((ha.eventually (lt_mem_nhds hcL)).mono fun n hn => mul_le_mul_of_nonneg_right hn.le (hu n))
    have hlim := (hc c).sub (hd C)
    rw [sub_zero] at hlim
    filter_upwards [hC, hlim.eventually (lt_mem_nhds hbc)] with n h₁ h₂
    exact lt_of_lt_of_le h₂ (sub_le_iff_le_add.mpr h₁)
  · intro b hb
    obtain ⟨c, hLc, hcb⟩ := exists_between hb
    obtain ⟨C, hC⟩ := mean_compare (f := fun n => a n * u n) (g := fun n => c * u n)
      ((ha.eventually (gt_mem_nhds hLc)).mono fun n hn => mul_le_mul_of_nonneg_right hn.le (hu n))
    have hlim := (hc c).add (hd C)
    rw [add_zero] at hlim
    filter_upwards [hC, hlim.eventually (gt_mem_nhds hcb)] with n h₁ h₂
    exact lt_of_le_of_lt h₁ h₂

/-- The observed coordinates, with mode number k = n + 1. -/
def scale (σ ω : ℕ → ℝ) (n : ℕ) : ℝ := σ n * ω n

/-- Readout from the first N coordinates of one field. -/
def statistic (y : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, ((n : ℝ) + 1) * (y n) ^ 2) / (N : ℝ)

theorem statistic_limit {ω σ : ℕ → ℝ} {L : ℝ}
    (hω : Tendsto (mean fun n => (ω n) ^ 2) atTop (𝓝 1))
    (hσ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L)) :
    Tendsto (statistic (scale σ ω)) atTop (𝓝 L) := by
  have h := weighted_mean (fun n => sq_nonneg (ω n)) hω hσ
  unfold statistic
  unfold mean at h
  simpa only [scale, mul_pow, mul_assoc] using h

#print axioms weighted_mean
#print axioms statistic_limit

end ADM.Quantum.HJ.Sample
