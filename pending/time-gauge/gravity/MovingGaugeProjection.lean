import MovingGaugeDomain

/-! # Hellinger contraction under a many-to-one observation

The observation can forget both a chart index and all gauge variables.
The two input densities need not be absolutely continuous with respect
to each other. -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {γ : Measure Ω} {μ ν : Measure X} {p : Ω → X} {f g : Ω → ℝ}

def observed (γ : Measure Ω) (p : Ω → X) (f : Ω → ℝ) :=
  (γ.withDensity (fun x => ENNReal.ofReal (f x ^ 2))).map p

private theorem transfer (hp : Measurable p) (hf : Measurable f)
    (he : observed γ p f = μ) {a : X → ℝ} (ha : Integrable a μ) :
    Integrable (fun x => f x ^ 2 * a (p x)) γ ∧
      (∫ x, f x ^ 2 * a (p x) ∂γ) = ∫ x, a x ∂μ := by
  subst μ
  have hm := (hf.pow_const 2).ennreal_ofReal
  have ht : ∀ᵐ x ∂γ, ENNReal.ofReal (f x ^ 2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h := (integrable_map_measure ha.aestronglyMeasurable hp.aemeasurable).mp ha
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_apply,ENNReal.toReal_ofReal (sq_nonneg _),mul_comm] using
      (integrable_withDensity_iff hm ht).mp h
  · rw [observed,integral_map hp.aemeasurable ha.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hm ht]
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem tangent (u v : ℝ) {a : ℝ} (ha : 0 < a) :
    u^2 * (1-a) + v^2 * (1-a⁻¹) ≤ (v-u)^2 := by
  field_simp
  nlinarith only [sq_nonneg (a*u-v)]

private theorem close {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) :
    (Real.sqrt r - 1)^2 ≤ (1-(Real.sqrt r+ε)) + r*(1-(Real.sqrt r+ε)⁻¹) + ε := by
  field_simp
  nlinarith only [mul_nonneg (Real.sqrt_nonneg r) he.le,Real.sq_sqrt hr,
    congrArg (fun x => x*(Real.sqrt r+ε)) (Real.sq_sqrt hr)]

/-- Contraction of the square-root distance. The representation of the
probability is by an actual pushforward of a weighted law. -/
theorem contraction [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ν ≪ μ) (hp : Measurable p) (hf : Measurable f) (hg : Measurable g)
    (hμ : observed γ p f = μ) (hν : observed γ p g = ν)
    (hd : Integrable (fun x => (g x - f x)^2) γ) :
    hellinger μ ν ≤ ∫ x, (g x - f x)^2 ∂γ := by
  let r := likelihood ν μ
  have hm : Measurable r := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hr : Integrable r μ := by
    simpa only [smul_eq_mul,mul_one] using
      ((integrable_rnDeriv_smul_iff h).mpr (integrable_const (1:ℝ)))
  have hi : Integrable (fun x => Real.sqrt (r x)) μ := by
    refine (hr.add (integrable_const (1:ℝ))).mono' hm.sqrt.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hx : 0 ≤ r x := ENNReal.toReal_nonneg
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt hx,sq_nonneg (Real.sqrt (r x) - 1)]
  have hl : Integrable (fun x => (Real.sqrt (r x)-1)^2) μ := by
    apply (hr.sub (hi.const_mul 2) |>.add (integrable_const (1:ℝ))).congr
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply,Pi.sub_apply]
      rw [sub_sq,Real.sq_sqrt (show 0 ≤ r x from ENNReal.toReal_nonneg)]
      ring
  apply le_of_forall_pos_le_add
  intro ε he
  let a (x : X) := Real.sqrt (r x) + ε
  have ha (x : X) : 0 < a x := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) he
  have h₁ : Integrable (fun x => 1-a x) μ :=
    (integrable_const _).sub (hi.add (integrable_const _))
  have h₂ : Integrable (fun x => 1-(a x)⁻¹) ν := by
    apply (integrable_const (1:ℝ)).sub
    refine bounded_int (B:=ε⁻¹) (hm.sqrt.add measurable_const).inv ?_
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (ha x))]
    exact inv_anti₀ he (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have h₃ : Integrable (fun x => r x * (1-(a x)⁻¹)) μ :=
    (integrable_rnDeriv_smul_iff h).mpr h₂
  obtain ⟨hx,hx'⟩ := transfer hp hf hμ h₁
  obtain ⟨hy,hy'⟩ := transfer hp hg hν h₂
  have hrw : (∫ x, r x * (1-(a x)⁻¹) ∂μ) = ∫ x, 1-(a x)⁻¹ ∂ν :=
    integral_rnDeriv_smul (f:=fun x => 1-(a x)⁻¹) h
  have ht := integral_mono (hx.add hy) hd (fun x => tangent (f x) (g x) (ha (p x)))
  have hw := integral_mono hl ((h₁.add h₃).add (integrable_const ε))
    (fun x => close (show 0 ≤ r x from ENNReal.toReal_nonneg) he)
  simp only [Pi.add_apply] at ht hw
  rw [integral_add hx hy,hx',hy'] at ht
  have hw₁ := integral_add (μ:=μ) (h₁.add h₃) (integrable_const ε)
  simp only [Pi.add_apply] at hw₁
  rw [hw₁,integral_add h₁ h₃,hrw,
    integral_const,show μ.real Set.univ = 1 by simp,one_smul] at hw
  exact hw.trans (add_le_add_right ht ε)

#print axioms contraction
end ADM.MovingGauge
