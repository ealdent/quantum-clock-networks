import HJSqueezeTower
import HJObservation

/-! # What a single comoving tensor sample can determine

On the selected Gaussian branch the normalized coordinates sqrt(k) a x
have the variance ratios of HJSqueezeTower. The frequency factor is a
fixed invertible map, so plain a x has the same obstruction to a perfect
one-sample clock, even on an infinite sequence of observations.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace ADM.Quantum.HJ.Sample.Squeeze
set_option maxHeartbeats 620000

open Flow

def comovingLaw (c t : ℝ) : Measure (ℕ → ℝ) :=
  (observations c t (fun _ => datum c)).map (scale (fun _ => size c t))

def rootFrequency (n : ℕ) := Real.sqrt (frequency n)

instance comoving_probability (c t : ℝ) : IsProbabilityMeasure (comovingLaw c t) :=
  Measure.isProbabilityMeasure_map (measurable_scale _).aemeasurable

theorem map_scale (s r : ℕ → ℝ) : (law r).map (scale s) = law (fun i => s i * r i) := by
  rw [law, law, Measure.map_map (measurable_scale s) (measurable_scale r)]
  congr 1
  funext x i
  simp only [Function.comp_apply, scale, mul_assoc]

variable {c c' : ℝ}

theorem scaled_sigma_sq (hc : c ≠ 0) (t : ℝ) (n : ℕ) :
    (rootFrequency n * (size c t * sigma c t (fun _ => datum c) n))^2 =
      1 + (hubble c * size c t / frequency n)^2 := by
  have hs := size_pos c t
  have hk := frequency_pos n
  have hp := spectral_value c t _ hc hk
  have hv : sigma c t (fun _ => datum c) n ^ 2 =
      variance (tensorWave c (frequency n) (datum c) t) := by
    rw [sigma_square t hc (show admissibleData c (fun _ => datum c) from fun _ => damped hc) n,
      (born c _ _ hc hk (damped hc) t).2.2.2]
  rw [Flow.spectrum, ← hv] at hp
  rw [rootFrequency, mul_pow, Real.sq_sqrt hk.le, mul_pow, div_pow, mul_pow]
  field_simp at hp ⊢
  linear_combination hp

theorem scaled_sigma (hc : c ≠ 0) (t : ℝ) (n : ℕ) :
    rootFrequency n * (size c t * sigma c t (fun _ => datum c) n) =
      ratio (hubble c * size c t) n := by
  have hs := size_pos c t
  have hk := frequency_pos n
  have hv := sigma_pos t hc (show admissibleData c (fun _ => datum c) from fun _ => damped hc) n
  have hn : 0 ≤ rootFrequency n * (size c t * sigma c t (fun _ => datum c) n) := by
    unfold rootFrequency
    positivity
  rw [← Real.sqrt_sq hn, scaled_sigma_sq hc t n]
  rfl

/-- Exact pushforward of the selected one-polarization product law. -/
theorem normalized_law (hc : c ≠ 0) (t : ℝ) :
    (comovingLaw c t).map (scale rootFrequency) = law (ratio (hubble c * size c t)) := by
  rw [comovingLaw, observations, map_scale, map_scale]
  exact congrArg law (funext (scaled_sigma hc t))

theorem comoving_eq (hc : c ≠ 0) (t : ℝ) :
    comovingLaw c t =
      (law (ratio (hubble c * size c t))).map (scale (fun n => (rootFrequency n)⁻¹)) := by
  rw [← normalized_law hc t, Measure.map_map (measurable_scale _) (measurable_scale _)]
  have h : scale (fun n => (rootFrequency n)⁻¹) ∘ scale rootFrequency = id := by
    funext x n
    have ht : 0 < rootFrequency n := Real.sqrt_pos.mpr (frequency_pos n)
    exact inv_mul_cancel_left₀ ht.ne' (x n)
  rw [h, Measure.map_id]

theorem comoving_ac (hc : c ≠ 0) (hc' : c' ≠ 0) (t u : ℝ) :
    comovingLaw c t ≪ comovingLaw c' u := by
  rw [comoving_eq hc, comoving_eq hc']
  exact (tower_ac _ _).map (measurable_scale _)

/-- The statistic receives only the complete comoving sequence,
without the value of the background scale used in its definition. -/
theorem comoving_exact {β : Type*} (hc : c ≠ 0) (hc' : c' ≠ 0) (t u : ℝ)
    (read : (ℕ → ℝ) → β) {b b' : β}
    (ht : ∀ᵐ x ∂comovingLaw c t, read x = b)
    (hu : ∀ᵐ x ∂comovingLaw c' u, read x = b') : b = b' := by
  obtain ⟨_, e, e'⟩ := (ht.and (hu.filter_mono (comoving_ac hc hc' t u).ae_le)).exists
  exact e.symm.trans e'

theorem no_time_estimator (hc : c ≠ 0) (read : (ℕ → ℝ) → ℝ) :
    ¬ ∀ t, ∀ᵐ x ∂comovingLaw c t, read x = t := by
  intro h
  exact zero_ne_one (comoving_exact hc hc 0 1 read (h 0) (h 1))

#print axioms comoving_probability
#print axioms map_scale
#print axioms scaled_sigma_sq
#print axioms scaled_sigma
#print axioms normalized_law
#print axioms comoving_eq
#print axioms comoving_ac
#print axioms comoving_exact
#print axioms no_time_estimator
end ADM.Quantum.HJ.Sample.Squeeze
