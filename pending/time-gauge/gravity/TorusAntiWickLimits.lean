import TorusAntiWickPhysical

/-! # Convergence of physical operators and their uniform symbol derivatives -/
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

abbrev Symbol := (AllMode → ℂ) → ℝ
abbrev End := ↥neutral →L[ℂ] ↥neutral

theorem physical_tendsto {α : Type} {l : Filter α} (f : α → Symbol)
    (hf : ∀ i, Measurable (f i)) {C : α → ℝ} (hC : ∀ i z, |f i z| ≤ C i)
    (hi : ∀ i (j : I), Invariant (component j) (f i))
    (g : Symbol) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    (hj : ∀ j : I, Invariant (component j) g)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ z, |f i z - g z| < ε) :
    Tendsto (fun i => physical (f i) (hf i) (hC i) (hi i)) l (𝓝 (physical g hg hD hj)) := by
  refine (Metric.tendsto_nhds (α:=End)).mpr fun ε he => ?_
  filter_upwards [h (ε/2) (half_pos he)] with i hi'
  change ‖physical (f i) (hf i) (hC i) (hi i) - physical g hg hD hj‖ < ε
  exact (physical_distance (f i) (hf i) (hC i) (hi i) g hg hD hj
    (fun z => (hi' z).le)).trans_lt (half_lt_self he)

instance neutralReal : NormedSpace ℝ ↥neutral := NormedSpace.restrictScalars ℝ ℂ ↥neutral

instance endReal : NormedSpace ℝ End := NormedSpace.restrictScalars ℝ ℂ End

instance endSMul : ContinuousSMul ℝ End where
  continuous_smul := by
    have h : Continuous (fun p : ℝ × End => (p.1 : ℂ) • p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
    simpa only [Complex.coe_smul] using h

section Diff
variable (f g : Symbol) (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hD : ∀ z, |g z| ≤ D)
    (hi : ∀ j : I, Invariant (component j) f) (hj : ∀ j : I, Invariant (component j) g)

include hC hD in
theorem difference_bound (t : ℝ) (z : AllMode → ℂ) :
    |t * (f z - g z)| ≤ |t| * (C+D) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hC z) (hD z))) (abs_nonneg _)

include hi hj in
theorem difference_invariant (t : ℝ) (j : I) :
    Invariant (component j) (fun z => t * (f z - g z)) := by
  intro s z
  dsimp only
  rw [hi j,hj j]

theorem physical_difference (t : ℝ) :
    physical (fun z => t * (f z - g z)) (measurable_const.mul (hf.sub hg))
      (difference_bound f g hC hD t) (difference_invariant f g hi hj t) =
      t • (physical f hf hC hi - physical g hg hD hj) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change ⟪x.val,operator (fun z => t * (f z - g z)) (measurable_const.mul (hf.sub hg))
    (difference_bound f g hC hD t) y.val⟫_ℂ =
    ⟪x.val,t • (operator f hf hC y.val - operator g hg hD y.val)⟫_ℂ
  rw [← Complex.coe_smul,inner_smul_right,inner_sub_right,
    operator_inner,operator_inner,operator_inner,
    ← integral_sub (weak_integrable f hf hC x.val y.val) (weak_integrable g hg hD x.val y.val),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [Complex.ofReal_mul,Complex.ofReal_sub]
  ring

end Diff

variable (f : ℝ → Symbol) (hf : ∀ t, Measurable (f t)) {C : ℝ → ℝ}
    (hC : ∀ t z, |f t z| ≤ C t) (hi : ∀ t (j : I), Invariant (component j) (f t))
    (r : ℝ) (g : Symbol) (hg : Measurable g) {D : ℝ} (hD : ∀ z, |g z| ≤ D)
    (hj : ∀ j : I, Invariant (component j) g)

theorem physical_derivative
    (h : ∀ ε > 0, ∀ᶠ t in 𝓝[≠] r, ∀ z, |(t-r)⁻¹ * (f t z - f r z) - g z| < ε) :
    HasDerivAt (fun t => physical (f t) (hf t) (hC t) (hi t)) (physical g hg hD hj) r := by
  refine (hasDerivAt_iff_tendsto_slope (𝕜:=ℝ) (F:=End)
    (f:=fun t => physical (f t) (hf t) (hC t) (hi t)) (f':=physical g hg hD hj) (x:=r)).mpr ?_
  have e := physical_tendsto (l:=𝓝[≠] r) (fun t z => (t-r)⁻¹ * (f t z - f r z))
    (fun t => measurable_const.mul ((hf t).sub (hf r)))
    (fun t => difference_bound _ _ (hC t) (hC r) (t-r)⁻¹)
    (fun t => difference_invariant _ _ (hi t) (hi r) (t-r)⁻¹) g hg hD hj h
  exact e.congr' (Eventually.of_forall fun t => physical_difference (f t) (f r) (hf t)
    (hf r) (hC t) (hC r) (hi t) (hi r) (t-r)⁻¹)

#print axioms physical_tendsto
#print axioms physical_difference
#print axioms physical_derivative

end ADM.Quantum.AntiWick.Infinite
