import TorusAntiWickLimits
import TorusAntiWickSquare

/-! # Strong convergence under bounded pointwise convergence of the symbols -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

open TorusSpace Wheeler

theorem operator_strong {ι α : Type} [DecidableEq ι] {l : Filter α} [l.IsCountablyGenerated]
    (f : α → (ι → ℂ) → ℝ) (hf : ∀ i, Measurable (f i))
    {C : α → ℝ} (hC : ∀ i z, |f i z| ≤ C i)
    (g : (ι → ℂ) → ℝ) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    {K : ℝ} (hb : ∀ᶠ i in l, ∀ᵐ z ∂law ι, |f i z - g z| ≤ K)
    (h : ∀ᵐ z ∂law ι, Tendsto (fun i => f i z) l (𝓝 (g z))) (x : Fock ι) :
    Tendsto (fun i => operator (f i) (hf i) (hC i) x) l (𝓝 (operator g hg hD x)) := by
  let v := analyze ι x
  let F := fun i z => |f i z - g z|^2 * ‖v z‖^2
  have hi : Integrable (fun z => ‖v z‖^2) (law ι) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm (i : α) : AEStronglyMeasurable (F i) (law ι) := by
    exact ((((hf i).sub hg).abs.pow_const 2).aestronglyMeasurable).mul hi.aestronglyMeasurable
  have hc : Tendsto (fun i => ∫ z, F i z ∂law ι) l (𝓝 (∫ _ : ι → ℂ, (0:ℝ) ∂law ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => K^2 * ‖v z‖^2)
      (Eventually.of_forall hm) ?_ (hi.const_mul _) ?_
    · filter_upwards [hb] with i hi'
      filter_upwards [hi'] with z hz
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _) (sq_nonneg _)
    · filter_upwards [h] with z hz
      simpa only [F,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
        (((hz.sub_const (g z)).abs.pow 2).mul_const (‖v z‖^2))
  rw [integral_zero] at hc
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun i => Real.sqrt (∫ z, F i z ∂law ι)) l (𝓝 0) := by
    simpa using hc.sqrt
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hd
  have hk : ∀ z, |f i z - g z| ≤ C i + D := fun z =>
    (abs_sub _ _).trans (add_le_add (hC i z) (hD z))
  rw [← ContinuousLinearMap.sub_apply,operator_sub (f i) (hf i) (hC i) g hg hD hk]
  exact Real.le_sqrt_of_sq_le (operator_square _ _ hk x)

theorem physical_strong {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    (f : α → Symbol) (hf : ∀ i, Measurable (f i))
    {C : α → ℝ} (hC : ∀ i z, |f i z| ≤ C i) (hi : ∀ i (j : I), Invariant (component j) (f i))
    (g : Symbol) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    (hj : ∀ j : I, Invariant (component j) g)
    {K : ℝ} (hb : ∀ᶠ i in l, ∀ᵐ z ∂law AllMode, |f i z - g z| ≤ K)
    (h : ∀ᵐ z ∂law AllMode, Tendsto (fun i => f i z) l (𝓝 (g z))) (x : neutral) :
    Tendsto (fun i => physical (f i) (hf i) (hC i) (hi i) x) l (𝓝 (physical g hg hD hj x)) :=
  tendsto_subtype_rng.mpr (operator_strong f hf hC g hg hD hb h x.val)

theorem physical_strong_derivative
    (f : ℝ → Symbol) (hf : ∀ t, Measurable (f t)) {C : ℝ → ℝ}
    (hC : ∀ t z, |f t z| ≤ C t) (hi : ∀ t (j : I), Invariant (component j) (f t))
    (r : ℝ) (g : Symbol) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    (hj : ∀ j : I, Invariant (component j) g)
    {K : ℝ} (hb : ∀ᶠ t in 𝓝[≠] r, ∀ᵐ z ∂law AllMode, |(t-r)⁻¹ * (f t z - f r z)| ≤ K)
    (h : ∀ᵐ z ∂law AllMode, HasDerivAt (fun t => f t z) (g z) r) (x : neutral) :
    HasDerivAt (fun t => physical (f t) (hf t) (hC t) (hi t) x) (physical g hg hD hj x) r := by
  refine (hasDerivAt_iff_tendsto_slope (𝕜:=ℝ) (F:=↥neutral)
    (f:=fun t => physical (f t) (hf t) (hC t) (hi t) x) (f':=physical g hg hD hj x) (x:=r)).mpr ?_
  have h₁ : ∀ᶠ t in 𝓝[≠] r, ∀ᵐ z ∂law AllMode,
      |(t-r)⁻¹ * (f t z - f r z) - g z| ≤ K + D := by
    filter_upwards [hb] with t ht
    filter_upwards [ht] with z hz
    exact (abs_sub _ _).trans (add_le_add hz (hD z))
  have h₂ : ∀ᵐ z ∂law AllMode, Tendsto (fun t => (t-r)⁻¹ * (f t z - f r z))
      (𝓝[≠] r) (𝓝 (g z)) := h.mono fun _ hz => hasDerivAt_iff_tendsto_slope.mp hz
  have e := physical_strong (l:=𝓝[≠] r) (fun t z => (t-r)⁻¹ * (f t z - f r z))
    (fun t => measurable_const.mul ((hf t).sub (hf r)))
    (fun t => difference_bound _ _ (hC t) (hC r) (t-r)⁻¹)
    (fun t => difference_invariant _ _ (hi t) (hi r) (t-r)⁻¹) g hg hD hj h₁ h₂ x
  exact e.congr' (Eventually.of_forall fun t => congrArg (fun A : End => A x)
    (physical_difference (f t) (f r) (hf t) (hf r) (hC t) (hC r) (hi t) (hi r) (t-r)⁻¹))

#print axioms operator_strong
#print axioms physical_strong
#print axioms physical_strong_derivative

end ADM.Quantum.AntiWick.Infinite
