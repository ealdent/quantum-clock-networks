import MovingGaugeFinite
import Mathlib.MeasureTheory.Integral.Prod

/-! # An arbitrary independent Gaussian block in a normed chart -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {μ : Measure E} {O : Set E} {K : E → H} {J M B : ℝ}

/-- The chart correction takes its values in the stronger norm. -/
structure Small (O : Set E) (K : E → H) (B M : ℝ) : Prop where
  patch : MeasurableSet O
  measurable : Measurable K
  bound : ∀ x ∈ O, ‖K x‖ ≤ B
  lip : ∀ x ∈ O, ∀ y ∈ O, ‖K x - K y‖ ≤ M * ‖x-y‖
  deriv : ∀ x ∈ O, HasFDerivAt K (fderiv ℝ K x) x
  norm : ∀ x ∈ O, ‖fderiv ℝ K x‖ ≤ M
  nonneg : 0 ≤ M

abbrev White (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A finite white block, in physical chart coordinates, independent of
the arbitrary residual law. No change-of-variables bound is assumed. -/
structure Window (μ : Measure E) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (J : ℝ) where
  n : ℕ
  L : White n →L[ℝ] E
  R : H →L[ℝ] White n
  project : ∀ v, ‖R v‖ ≤ ‖v‖
  trace : ∑ i, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖^2 ≤ J
  small : ‖L‖^2 ≤ J
  γ : Measure (White n)
  ν : Measure E
  white : Standard γ
  prob : IsProbabilityMeasure γ
  tail : IsProbabilityMeasure ν
  law : Measure.map (fun p : E × White n => p.1 + L p.2) (ν.prod γ) = μ

namespace Window

variable (W : Window μ H J)

omit [MeasurableSpace H] [BorelSpace H] in
theorem split {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun y => ∫ z, f (y + W.L z) ∂W.γ) W.ν ∧
    (∫ x, f x ∂μ) = ∫ y, (∫ z, f (y + W.L z) ∂W.γ) ∂W.ν := by
  letI := W.prob
  letI := W.tail
  let φ (p : E × White W.n) := p.1 + W.L p.2
  have hm : Measurable φ := (show Continuous φ by unfold φ; fun_prop).measurable
  have hi : Integrable (fun p => f (φ p)) (W.ν.prod W.γ) :=
    (integrable_const C).mono' (hf.comp hm).aestronglyMeasurable (Eventually.of_forall fun _ => hc _)
  refine ⟨hi.integral_prod_left,?_⟩
  have he := integral_map (μ:=W.ν.prod W.γ) hm.aemeasurable
    (f:=f) hf.aestronglyMeasurable
  rw [show Measure.map φ _ = μ from W.law] at he
  exact he.trans (integral_prod _ hi)

def corrected (K : E → H) (x : E) := x + W.L (W.R (K x))

theorem corrected_measurable (hk : Measurable K) : Measurable (W.corrected K) :=
  measurable_id.add (W.L.continuous.measurable.comp (W.R.continuous.measurable.comp hk))

omit [BorelSpace E] [SecondCountableTopology E] [BorelSpace H] in
/-- This bound sums the actual columns in whitened coordinates. -/
theorem slice_hs (h : Small O K B M) (x : E) (hx : x ∈ O) :
    ∑ i, ‖W.R ((fderiv ℝ K x) (W.L (EuclideanSpace.basisFun (Fin W.n) ℝ i)))‖^2 ≤ M^2*J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left W.trace (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((W.project _).trans
    (((fderiv ℝ K x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.norm x hx) (norm_nonneg _)))) 2

omit [SecondCountableTopology E] in
theorem block (h : Small O K B M) (hd : M^2*J < 1)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (t : ℝ) (y : E) :
    2*t * (∫ z in (fun z => y + W.L z) ⁻¹' O, f (W.corrected K (y + W.L z)) ∂W.γ) ≤
      price B (M^2*J) * (∫ z, f (y + W.L z)^2 ∂W.γ) + t^2 := by
  letI := W.prob
  let φ (z : White W.n) := y + W.L z
  let κ (z : White W.n) := W.R (K (φ z))
  have hφ : Measurable φ := (show Continuous φ by unfold φ; fun_prop).measurable
  have hl : M*‖W.L‖ < 1 := by
    have he := (mul_le_mul_of_nonneg_left W.small (sq_nonneg M)).trans_lt hd
    nlinarith [sq_nonneg (M*‖W.L‖-1)]
  have hinj (x : White W.n) (hx : x ∈ φ ⁻¹' O) (z : White W.n) (hz : z ∈ φ ⁻¹' O)
      (he : ‖x-z‖ = ‖κ x - κ z‖) : x = z := by
    by_contra hn
    have hj : ‖κ x - κ z‖ ≤ M * ‖W.L‖ * ‖x-z‖ := by
      unfold κ
      rw [← map_sub]
      refine ((W.project _).trans (h.lip (φ x) hx (φ z) hz)).trans ?_
      unfold φ
      rw [add_sub_add_left_eq_sub,← map_sub,mul_assoc]
      exact mul_le_mul_of_nonneg_left (W.L.le_opNorm _) h.nonneg
    exact (he.trans_le hj).not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) hl)
  have hp : Set.InjOn (fun z => z + κ z) (φ ⁻¹' O) := by
    intro x hx z hz he
    apply hinj x hx z hz
    have hsub : x-z = κ z - κ x := sub_eq_sub_iff_add_eq_add.mpr (by dsimp only at he; rw [he,add_comm z])
    rw [hsub,norm_sub_rev]
  have hm : Set.InjOn (fun z => z - κ z) (φ ⁻¹' O) := by
    intro x hx z hz he
    apply hinj x hx z hz
    have hsub : x-z = κ x - κ z := by
      dsimp only at he
      exact sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _))
    rw [hsub]
  have hD (z : White W.n) (hz : z ∈ φ ⁻¹' O) :
      HasFDerivAt κ (W.R.comp ((fderiv ℝ K (φ z)).comp W.L)) z :=
    W.R.hasFDerivAt.comp z ((h.deriv (φ z) hz).comp z (W.L.hasFDerivAt.const_add y))
  have hF := finite_comparison W.white (EuclideanSpace.basisFun (Fin W.n) ℝ)
    (hφ h.patch) (W.R.continuous.measurable.comp (h.measurable.comp hφ))
    hD hp hm hd (fun z hz => (W.project _).trans (h.bound (φ z) hz))
    (fun z hz => W.slice_hs h (φ z) hz) (hf.comp hφ) (fun _ => hc _) t
  simpa only [corrected,Function.comp_apply,φ,κ,map_add,add_assoc] using hF

theorem fold {d : ℝ} (ho : MeasurableSet O) (hk : Measurable K)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (t : ℝ)
    (hw : ∀ y, 2*t * (∫ z in (fun z => y + W.L z) ⁻¹' O, f (W.corrected K (y + W.L z)) ∂W.γ) ≤
      price B d * (∫ z, f (y + W.L z)^2 ∂W.γ) + t^2) :
    2*t * (∫ x in O, f (W.corrected K x) ∂μ) ≤
      price B d * (∫ x, f x^2 ∂μ) + t^2 := by
  letI := W.tail
  let F := O.indicator fun x => f (W.corrected K x)
  have hF : Measurable F :=
    (hf.comp (W.corrected_measurable hk)).indicator ho
  have hC (x : E) : ‖F x‖ ≤ C := by
    by_cases h : x ∈ O
    · simpa only [F,Set.indicator_of_mem h] using hc (W.corrected K x)
    · rw [show F x = 0 from Set.indicator_of_notMem h _,norm_zero]
      exact (norm_nonneg _).trans (hc x)
  obtain ⟨il,el⟩ := W.split hF hC
  obtain ⟨ir,er⟩ := W.split (hf.pow_const 2)
    (C:=C^2) (fun x => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc x) 2)
  unfold F at el
  rw [integral_indicator ho] at el
  rw [el,er,← integral_const_mul,← integral_const_mul]
  have he : t^2 = ∫ _ : E, t^2 ∂W.ν := by simp
  rw [he,← integral_add (ir.const_mul _) (integrable_const _)]
  refine integral_mono (il.const_mul _) ((ir.const_mul _).add (integrable_const _)) fun y => ?_
  have hi : (fun z => F (y + W.L z)) = ((fun z => y + W.L z) ⁻¹' O).indicator
      (fun z => f (W.corrected K (y + W.L z))) := by
    funext z
    by_cases hz : y + W.L z ∈ O <;> simp [F,Set.indicator,hz]
  dsimp only
  change 2*t * (∫ z, F (y + W.L z) ∂W.γ) ≤ _
  rw [hi,integral_indicator ((show Continuous (fun z => y + W.L z) by fun_prop).measurable ho)]
  exact hw y

theorem bound (h : Small O K B M) (hd : M^2*J < 1)
    {f : E → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) (t : ℝ) :
    2*t * (∫ x in O, f (W.corrected K x) ∂μ) ≤
      price B (M^2*J) * (∫ x, f x^2 ∂μ) + t^2 := by
  exact W.fold h.patch h.measurable hf hc t (W.block h hd hf hc t)

#print axioms fold
#print axioms bound
#print axioms split
#print axioms slice_hs
#print axioms block
end Window
end ADM.MovingGauge
