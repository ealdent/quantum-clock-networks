import HalfMomentsExtension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A representing measure with all prescribed power moments

The k-th cutoff of x^n is the positive part of
x^n − x^(n+1)/(k+1). Its integrated deficit is bounded by the
prescribed (n+1)-st moment divided by k+1.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Moments.Ray
open Polynomial MeasureTheory Filter Topology
open scoped NNReal CompactlySupported ENNReal
set_option maxHeartbeats 1400000

private def rate (k : ℕ) := 1 / ((k : ℝ)+1)

private theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def cut (n k : ℕ) : C_c(ℝ≥0,ℝ) where
  toFun x := max 0 ((x:ℝ)^n - rate k * (x:ℝ)^(n+1))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := (k:ℝ≥0)+1))
    intro x hx
    have ht : (k:ℝ)+1 ≤ (x:ℝ) := by
      have he : (k:ℝ≥0)+1 < x := not_le.mp (fun h => hx ⟨zero_le _,h⟩)
      simpa using (NNReal.coe_le_coe.mpr he.le)
    have hb : 1 ≤ rate k * (x:ℝ) := by
      rw [rate,one_div,le_inv_mul_iff₀ (by positivity),mul_one]
      exact ht
    apply max_eq_left
    rw [sub_nonpos,pow_succ,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) hb

private theorem cut_nonneg (n k : ℕ) (x : ℝ≥0) : 0 ≤ cut n k x := le_max_left _ _

private theorem cut_mono (n : ℕ) (x : ℝ≥0) : Monotone (fun k => cut n k x) := by
  intro k l hkl
  have h : rate l ≤ rate k :=
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hkl) le_rfl)
  exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right h (by positivity)) _)

private theorem cut_limit (n : ℕ) (x : ℝ≥0) :
    Tendsto (fun k => cut n k x) atTop (𝓝 ((x:ℝ)^n)) := by
  have e : Tendsto (fun k => (x:ℝ)^n - rate k * (x:ℝ)^(n+1)) atTop (𝓝 ((x:ℝ)^n)) := by
    simpa using (tendsto_const_nhds (x := (x:ℝ)^n)).sub (rate_zero.mul_const ((x:ℝ)^(n+1)))
  simpa only [max_eq_right (show 0 ≤ (x:ℝ)^n by positivity)] using
    (tendsto_const_nhds (x := (0:ℝ))).max e

private theorem cut_integrals {L : ℝ[X] →ₗ[ℝ] ℝ} {μ : Measure ℝ≥0}
    (hc : ∀ (p q : ℝ[X]) (f : C_c(ℝ≥0,ℝ)),
        (∀ x : ℝ≥0, p.eval (x:ℝ) ≤ f x) → (∀ x : ℝ≥0, f x ≤ q.eval (x:ℝ)) →
        L p ≤ ∫ x, f x ∂μ ∧ (∫ x, f x ∂μ) ≤ L q) (n : ℕ) :
    Tendsto (fun k => ∫ x, cut n k x ∂μ) atTop (𝓝 (L (X^n))) := by
  have h (k : ℕ) : L (X^n) - rate k * L (X^(n+1)) ≤ ∫ x, cut n k x ∂μ ∧
      (∫ x, cut n k x ∂μ) ≤ L (X^n) := by
    have h := hc (X^n-rate k • X^(n+1)) (X^n) (cut n k) (fun x => by
      rw [eval_sub,smul_eq_C_mul,eval_mul,eval_C,eval_pow,eval_pow,eval_X]
      exact le_max_right _ _) (fun x => by
      rw [eval_pow,eval_X]
      exact max_le (by positivity) (sub_le_self _ (mul_nonneg (by unfold rate; positivity)
        (by positivity))))
    rwa [map_sub,map_smul,smul_eq_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun k => (h k).1) (fun k => (h k).2)
  simpa using (tendsto_const_nhds (x := L (X^n))).sub (rate_zero.mul_const (L (X^(n+1))))

theorem power_moments (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ p, OnRay p → 0 ≤ L p) :
    ∃ μ : Measure ℝ≥0, ∀ n : ℕ,
      Integrable (fun x : ℝ≥0 => (x:ℝ)^n) μ ∧
      (∫ x : ℝ≥0, (x:ℝ)^n ∂μ) = L (X^n) := by
  obtain ⟨μ,hμ,hc⟩ := compare L hL
  letI := hμ
  refine ⟨μ,fun n => ?_⟩
  have hi (k : ℕ) : Integrable (cut n k) μ :=
    (cut n k).continuous.integrable_of_hasCompactSupport (cut n k).hasCompactSupport
  have ht := ENNReal.tendsto_ofReal (cut_integrals hc n)
  have he (k : ℕ) : ENNReal.ofReal (∫ x, cut n k x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (cut n k x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (cut_nonneg n k))
  simp only [he] at ht
  have hm := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (f := fun k x => ENNReal.ofReal (cut n k x)) (F := fun x => ENNReal.ofReal ((x:ℝ)^n))
    (fun k => (hi k).aemeasurable.ennreal_ofReal)
    (Eventually.of_forall fun x => fun _ _ h => ENNReal.ofReal_le_ofReal (cut_mono n x h))
    (Eventually.of_forall fun x => ENNReal.tendsto_ofReal (cut_limit n x))
  have hlim := tendsto_nhds_unique hm ht
  have hn : (0 : ℝ≥0 → ℝ) ≤ᵐ[μ] (fun x => (x:ℝ)^n) :=
    Eventually.of_forall (fun x => pow_nonneg x.property _)
  have hit : Integrable (fun x : ℝ≥0 => (x:ℝ)^n) μ := by
    refine ⟨(show Continuous (fun x : ℝ≥0 => (x:ℝ)^n) by fun_prop).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn,hlim]
    exact ENNReal.ofReal_lt_top
  exact ⟨hit,tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone
    (f := fun k x => cut n k x) hi hit (Eventually.of_forall (cut_mono n))
    (Eventually.of_forall (cut_limit n))) (cut_integrals hc n)⟩

#print axioms power_moments
end ADM.Quantum.HalfFock.Moments.Ray
