import GraphKinematicsWeighted

/-! # From the ordinary derivative of a graph position to the score bound -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Gaussian
open MeasureTheory MovingGauge
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {γ : Measure E} [IsProbabilityMeasure γ]
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]

/-- F is a bounded extension of each readout on one chart. For example,
use the value at a fixed configuration outside a slightly larger patch. -/
structure Patch (D : Type) [CommRing D] [Algebra ℂ D] [StarRing D]
    (γ : Measure E) where
  c : Chart D (Lp ℂ 2 γ)
  χ : E → ℝ
  X : ℝ
  nonneg : 0 ≤ X
  measurable : Measurable χ
  bounded : ∀ z, |χ z| ≤ X
  lip : ∀ z z', |χ z-χ z'| ≤ X*‖z-z'‖
  init : ∀ᵐ z ∂γ, c.start z = (χ z:ℂ)
  F : D → E → ℂ
  meas : ∀ a, Measurable (F a)
  cap : ∀ a, ∃ M : ℝ, ∀ z, ‖F a z‖ ≤ M
  acts : ∀ a v, ∀ᵐ z ∂γ, c.read a v z = F a z * v z

namespace Patch
variable (p : Patch D γ)

omit [IsProbabilityMeasure γ] in
theorem mean (a : D) :
    p.c.avg a = ∫ z, (p.χ z:ℂ)^2 * p.F a z ∂γ := by
  rw [Chart.avg,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p.init,p.acts a p.c.start] with z hx hy
  rw [RCLike.inner_apply,hy,hx]
  change p.F a z * (p.χ z:ℂ) * conj (p.χ z:ℂ) = _
  rw [Complex.conj_ofReal]
  ring

def raw (a : D) (T : E → E) (z : E) := (p.χ z:ℂ)^2 * p.F a (T z)

theorem raw_int (a : D) {T : E → E} (h : Measurable T) : Integrable (p.raw a T) γ := by
  obtain ⟨M,hM⟩ := p.cap a
  refine (integrable_const (p.X^2 * M)).mono'
    ((p.measurable.complex_ofReal.pow_const 2).mul ((p.meas a).comp h)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun z => ?_
  rw [raw,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (p.bounded z) _) (hM _) (norm_nonneg _) (sq_nonneg _)

theorem variation {T : ℝ → E → E} (h₀ : ∀ z, T 0 z = z)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Measurable (T t)) (a b : D)
    (hd : ∀ z, p.χ z ≠ 0 → HasDerivAt (fun t => p.F a (T t z)) (p.F b z) 0)
    (hb : ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ∀ z, p.χ z ≠ 0 →
      ‖p.F a (T t z)-p.F a z‖ ≤ M*|t|) :
    HasDerivAt (fun t => ∫ z, p.raw a (T t) z ∂γ) (p.c.avg b) 0 := by
  obtain ⟨M,hM⟩ := hb
  let g (t : ℝ) z := t⁻¹ • (p.raw a (T t) z - p.raw a (T 0) z)
  have h₁ : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (g t) γ := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    exact (((p.raw_int a ht).sub (p.raw_int a hm.self_of_nhds)).smul t⁻¹).aestronglyMeasurable
  have h₂ : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ z ∂γ, ‖g t z‖ ≤ p.X^2 * |M| := by
    filter_upwards [hM.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    have hp : t ≠ 0 := hn
    refine Eventually.of_forall fun z => ?_
    unfold g raw
    rw [h₀,←mul_sub,norm_smul,Real.norm_eq_abs,abs_inv,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,inv_mul_le_iff₀ (abs_pos.mpr hp)]
    by_cases hz : p.χ z = 0
    · rw [hz,abs_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
      positivity
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (p.bounded z) 2)
      ((ht z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg t)))
        (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
    ring
  have h₃ : ∀ᵐ z ∂γ, Tendsto (fun t => g t z) (𝓝[≠] 0)
      (𝓝 ((p.χ z:ℂ)^2 * p.F b z)) := by
    refine Eventually.of_forall fun z => ?_
    by_cases hz : p.χ z = 0
    · simp [g,raw,hz]
    simpa only [zero_add,g,raw] using
      ((hd z hz).const_mul ((p.χ z:ℂ)^2)).tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero,p.mean]
  refine (tendsto_integral_filter_of_dominated_convergence
    _ h₁ h₂ (integrable_const _) h₃).congr' ?_
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  unfold g
  rw [integral_smul,integral_sub (p.raw_int a ht)
    (p.raw_int a hm.self_of_nhds),zero_add]

end Patch
end Gaussian
#print axioms Gaussian.Patch.variation
end ADM.GraphKinematics
