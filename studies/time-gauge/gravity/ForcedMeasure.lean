import ForcedMeasureBase
import ForcedBound

/-!
# Escape from every fixed volume cutoff

The controlling moment is a test in W. Neither the volume nor its
expectation is required to be an admissible test. Even without
measurability of the volume event we bound its outer measure.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 900000

theorem moment_threshold (z : Q) (r d : ℝ) (hd : 0 ≤ d) (hrd : r^5 ≤ d^3)
    (h : region.calculus.value z metric.v ≤ r) :
    3 ≤ d * (inverseMoment.val z).re := by
  have hp := inverseMoment_pos z
  have b : (3:ℝ)^3 ≤ (region.calculus.value z metric.v)^5 *
      (inverseMoment.val z).re^3 := by
    rw [inverseMoment_value,Complex.ofReal_re]
    exact (show (3:ℝ)^3 = 27 by norm_num).trans_le (lowerSq_bound z)
  have e := (pow_le_pow_left₀ (volume_positive z).le h 5).trans hrd
  by_contra! hlt
  have hpow := pow_lt_pow_left₀ hlt (mul_nonneg hd hp.le) (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow] at hpow
  exact hpow.not_ge (b.trans (mul_le_mul_of_nonneg_right e (pow_pos hp 3).le))

namespace Law
section Single
variable {Ω : Type*} [MeasurableSpace Ω] {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ}
  {μ : Measure Ω} {σ : Ω → Q} [IsProbabilityMeasure μ] (h : Law W ℓ μ σ)
include h

theorem mass_le_of_pow (hp : inverseMoment ∈ W) (r d : ℝ) (hd : 0 ≤ d) (hrd : r^5 ≤ d^3) :
    μ.real {x | region.calculus.value (σ x) metric.v ≤ r} ≤
      d * (ℓ inverseMoment).re / 3 := by
  let F := fun x => (inverseMoment.val (σ x)).re
  have hi : Integrable F μ := (h.integrable hp).re
  have he : (ℓ inverseMoment).re = ∫ x, F x ∂μ := h.re_eval hp
  have hs : {x | region.calculus.value (σ x) metric.v ≤ r} ⊆ {x | 3 ≤ d * F x} :=
    fun x hx => moment_threshold (σ x) r d hd hrd hx
  have m := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg hd (inverseMoment_pos (σ x)).le)
    (hi.const_mul d) 3
  rw [integral_const_mul,← he] at m
  exact (measureReal_mono hs).trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    ((mul_comm _ _).trans_le m))

/-- The exact exponent 5/3, parameterized by a positive cube root. -/
theorem mass_le_cube (hp : inverseMoment ∈ W) (r : ℝ) (hr : 0 < r) :
    μ.real {x | region.calculus.value (σ x) metric.v ≤ r^3} ≤
      r^5 * (ℓ inverseMoment).re / 3 :=
  h.mass_le_of_pow hp (r^3) (r^5) (pow_pos hr _).le (by rw [← pow_mul,← pow_mul])

/-- A polynomial upper bound for an arbitrary positive cutoff. -/
theorem mass_le (hp : inverseMoment ∈ W) (r : ℝ) (hr : 0 < r) :
    μ.real {x | region.calculus.value (σ x) metric.v ≤ r} ≤
      max 1 (r^2) * (ℓ inverseMoment).re / 3 := by
  apply h.mass_le_of_pow hp r (max 1 (r^2)) (zero_le_one.trans (le_max_left _ _))
  rcases le_total r 1 with a|a
  · exact (pow_le_one₀ hr.le a).trans (one_le_pow₀ (le_max_left _ _))
  · calc
      r^5 ≤ r^6 := pow_le_pow_right₀ a (by decide)
      _ = (r^2)^3 := (pow_mul r 2 3)
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) 3

end Single

/-- The sample spaces, measures and test subspaces may all vary along
the filter. Every fixed positive cutoff has asymptotically zero mass. -/
theorem escape {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {W : ι → Submodule ℂ Wave} {ℓ : ι → Wave →ₗ[ℂ] ℂ}
    {μ : ∀ i, Measure (Ω i)} {σ : ∀ i, Ω i → Q} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} (h : ∀ i, Law (W i) (ℓ i) (μ i) (σ i))
    (hp : ∀ i, inverseMoment ∈ W i)
    (h0 : Tendsto (fun i => (ℓ i inverseMoment).re) l (𝓝 0))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => (μ i).real {x | region.calculus.value (σ i x) metric.v ≤ r}) l (𝓝 0) := by
  have ht := (h0.const_mul (max 1 (r^2))).div_const 3
  rw [mul_zero,zero_div] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun i => (h i).mass_le (hp i) r hr)

/-- Even a growing cutoff rᵢ³ loses its mass if rᵢ⁵ times the
controlling moment tends to zero. -/
theorem escape_moving {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {W : ι → Submodule ℂ Wave} {ℓ : ι → Wave →ₗ[ℂ] ℂ}
    {μ : ∀ i, Measure (Ω i)} {σ : ∀ i, Ω i → Q} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} (h : ∀ i, Law (W i) (ℓ i) (μ i) (σ i))
    (hp : ∀ i, inverseMoment ∈ W i)
    (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (h0 : Tendsto (fun i => r i ^ 5 * (ℓ i inverseMoment).re) l (𝓝 0)) :
    Tendsto (fun i => (μ i).real {x | region.calculus.value (σ i x) metric.v ≤ r i ^ 3})
      l (𝓝 0) := by
  have ht := h0.div_const 3
  rw [zero_div] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) (fun i => (h i).mass_le_cube (hp i) (r i) (hr i))

end Law
#print axioms moment_threshold
#print axioms Law.mass_le_of_pow
#print axioms Law.mass_le_cube
#print axioms Law.mass_le
#print axioms Law.escape
#print axioms Law.escape_moving
end ADM.Quantum.Forced
