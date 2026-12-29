import HJSampleCesaro
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A common probability-one set for all scales

Only pairwise independence is required. The law of large numbers is applied
to the squares of the unscaled coordinates, whose law is independent of mode.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ADM.Quantum.HJ.Sample

theorem standard_square_integrable :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by simp)).integrable_sq

theorem standard_square_integral : (∫ x, x ^ 2 ∂gaussianReal 0 1) = (1 : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero, NNReal.coe_one] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → ℝ}

/-- Mean square convergence for pairwise independent standard normal coordinates. -/
theorem squares_ae (hm : ∀ n, AEMeasurable (ξ n) μ)
    (hl : ∀ n, μ.map (ξ n) = gaussianReal 0 1)
    (hi : Pairwise fun i j => IndepFun (ξ i) (ξ j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (mean fun n => ξ n ω ^ 2) atTop (𝓝 1) := by
  let X (n : ℕ) (ω : Ω) := ξ n ω ^ 2
  have hs : Measurable fun x : ℝ => x ^ 2 := measurable_id'.pow_const 2
  have hd (n : ℕ) : IdentDistrib (X n) (fun x : ℝ => x ^ 2) μ (gaussianReal 0 1) := by
    have h : IdentDistrib (ξ n) id μ (gaussianReal 0 1) :=
      ⟨hm n, measurable_id.aemeasurable, (hl n).trans Measure.map_id.symm⟩
    exact h.comp hs
  have h₀ := (hd 0).integrable_iff.mpr standard_square_integrable
  have hmean := (hd 0).integral_eq.trans standard_square_integral
  have h := strong_law_ae_real X h₀
    (fun _ _ hne => (hi hne).comp hs hs)
    (fun n => (hd n).trans (hd 0).symm)
  rw [hmean] at h
  exact h

/-- This ordering of the quantifiers does not intersect uncountably many
probability-one sets. The same full set works for all admissible scales. -/
theorem all_scales_ae (hm : ∀ n, AEMeasurable (ξ n) μ)
    (hl : ∀ n, μ.map (ξ n) = gaussianReal 0 1)
    (hi : Pairwise fun i j => IndepFun (ξ i) (ξ j) μ) :
    ∀ᵐ ω ∂μ, ∀ (σ : ℕ → ℝ) (L : ℝ),
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * σ n ^ 2) atTop (𝓝 L) →
      Tendsto (statistic (scale σ (fun n => ξ n ω))) atTop (𝓝 L) := by
  filter_upwards [squares_ae hm hl hi] with ω hω σ L hσ
  exact statistic_limit hω hσ

#print axioms standard_square_integrable
#print axioms standard_square_integral
#print axioms squares_ae
#print axioms all_scales_ae

end ADM.Quantum.HJ.Sample
