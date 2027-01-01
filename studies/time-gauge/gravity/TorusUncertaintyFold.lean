import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Compact determination of a folded law from its cosine moments -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem bounded_series (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) (t : ℝ) :
    HasSum (fun n : ℕ => ((t:ℂ)*Complex.I)^n / (n.factorial:ℂ) * (↑(∫ x, f x ^ n ∂μ):ℂ))
      (charFun (μ.map f) t) := by
  let a (n : ℕ) := ((t:ℂ)*Complex.I)^n / (n.factorial:ℂ)
  have hsum : Summable (fun n => ‖a n‖) := by
    simp only [a,norm_div,norm_pow,Complex.norm_natCast]
    exact (NormedSpace.expSeries_div_hasSum_exp ℝ _).summable
  rw [charFun_apply_real,integral_map hf.measurable.aemeasurable (by fun_prop)]
  have he := hasSum_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x => a n * ((f x)^n : ℝ)) (f:=fun x => Complex.exp ((t:ℂ)*(f x:ℂ)*Complex.I))
    (fun n _ => ‖a n‖) (fun n => by fun_prop)
    (fun n => ae_of_all _ fun x => by
      rw [norm_mul,Complex.norm_real,norm_pow,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (hb x)))
    (ae_of_all _ fun _ => hsum) (integrable_const _) (ae_of_all _ fun x => by
      rw [Complex.exp_eq_exp_ℂ]
      refine (NormedSpace.expSeries_div_hasSum_exp ℂ _).congr_fun fun n => ?_
      simp only [a,Complex.ofReal_pow,mul_pow]
      ring)
  simpa only [a,integral_const_mul,integral_complex_ofReal] using he

private theorem oscillation_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (n : ℕ) (k : ℤ) :
    Integrable (fun x => Real.cos (f x) ^ n * Real.cos (k * f x)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
    (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem recursion (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf : Continuous f) (n : ℕ) (k : ℤ) :
    2 * (∫ x, Real.cos (f x) ^ (n+1) * Real.cos (k * f x) ∂μ) =
      (∫ x, Real.cos (f x) ^ n * Real.cos (((k+1:ℤ):ℝ) * f x) ∂μ) +
      (∫ x, Real.cos (f x) ^ n * Real.cos (((k-1:ℤ):ℝ) * f x) ∂μ) := by
  rw [← integral_const_mul,← integral_add (oscillation_integrable μ hf n _)
    (oscillation_integrable μ hf n _)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,
    Real.cos_add,Real.cos_sub,pow_succ]
  ring

/-- Equal cosine samples at integer multiples imply the two real variables
    have the same law after applying cosine. -/
theorem fold_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k : ℤ, (∫ x, Real.cos (k * f x) ∂μ) = (∫ x, Real.cos (k * g x) ∂ν)) :
    μ.map (fun x => Real.cos (f x)) = ν.map (fun x => Real.cos (g x)) := by
  have hm (n : ℕ) (k : ℤ) :
      (∫ x, Real.cos (f x)^n * Real.cos (k * f x) ∂μ) =
      (∫ x, Real.cos (g x)^n * Real.cos (k * g x) ∂ν) := by
    induction n generalizing k with
    | zero => simpa only [pow_zero,one_mul] using h k
    | succ n ih =>
      apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
      rw [recursion μ hf,recursion ν hg,ih,ih]
  have hm' (n : ℕ) : (∫ x, Real.cos (f x)^n ∂μ) = (∫ x, Real.cos (g x)^n ∂ν) := by
    simpa using hm n 0
  apply Measure.ext_of_charFun
  funext t
  have hu := bounded_series μ (Real.continuous_cos.comp hf) (fun _ => Real.abs_cos_le_one _) t
  simp only [Function.comp_apply,hm'] at hu
  exact hu.unique (bounded_series ν (Real.continuous_cos.comp hg) (fun _ => Real.abs_cos_le_one _) t)

#print axioms fold_eq
end ADM.Quantum.TorusAtlas.Uncertainty
