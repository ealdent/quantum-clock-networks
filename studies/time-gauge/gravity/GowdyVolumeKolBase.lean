import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Continuous normalized Gram kernels on the momentum line

Positivity is tested on arbitrary finite sets of real momenta with
complex weights. A realization is a complete Hilbert space generated
by a continuous family of unit vectors with the prescribed overlaps.
-/
noncomputable section
namespace ADM.Gowdy.VolumeKol
open Filter Set UniformSpace
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {K : ℝ → ℝ → ℂ}

structure Normalized (K : ℝ → ℝ → ℂ) : Prop where
  diag : ∀ p, K p p = 1
  hermitian : ∀ p q, conj (K q p) = K p q
  continuous : Continuous (Function.uncurry K)
  positive : ∀ (F : Finset ℝ) (w : ℝ → ℂ),
    0 ≤ (∑ p ∈ F, ∑ q ∈ F, conj (w p) * w q * K p q).re

structure Realization (K : ℝ → ℝ → ℂ) where
  E : Type
  [group : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  e : ℝ → E
  continuous : Continuous e
  unit : ∀ p, ‖e p‖ = 1
  gram : ∀ p q, ⟪e p,e q⟫_ℂ = K p q
  dense : Dense (Submodule.span ℂ (range e) : Set E)

attribute [instance] Realization.group Realization.inner Realization.complete

instance Realization.separable (R : Realization K) : TopologicalSpace.SeparableSpace R.E := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  rw [← R.dense.closure_eq]
  exact (TopologicalSpace.isSeparable_range R.continuous).span.closure

theorem Realization.normalized (R : Realization K) : Normalized K where
  diag p := by
    rw [← R.gram,inner_self_eq_norm_sq_to_K,R.unit]
    simp
  hermitian p q := by rw [← R.gram,← R.gram,inner_conj_symm]
  continuous := by
    have he : Function.uncurry K = fun x : ℝ × ℝ => ⟪R.e x.1,R.e x.2⟫_ℂ :=
      funext fun x => (R.gram x.1 x.2).symm
    rw [he]
    exact (R.continuous.comp continuous_fst).inner (R.continuous.comp continuous_snd)
  positive F w := by
    have he := inner_self_nonneg (𝕜 := ℂ) (x := ∑ p ∈ F, w p • R.e p)
    rw [sum_inner] at he
    simp only [inner_sum] at he
    simp only [inner_smul_left] at he
    simp only [inner_smul_right,R.gram,RCLike.re_to_complex] at he
    simpa only [mul_assoc] using he

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : ℝ → E}

theorem seed_unit (hd : ∀ p, K p p = 1) (he : ∀ p q, ⟪e p,e q⟫_ℂ = K p q)
    (p : ℝ) : ‖e p‖ = 1 := by
  have h : ‖e p‖^2 = (⟪e p,e p⟫_ℂ).re := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [he,hd,Complex.one_re] at h
  nlinarith only [h,norm_nonneg (e p)]

theorem seed_continuous (hd : ∀ p, K p p = 1) (hc : Continuous (Function.uncurry K))
    (he : ∀ p q, ⟪e p,e q⟫_ℂ = K p q) : Continuous e := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous (fun q => (K q p).re) :=
    Complex.continuous_re.comp (hc.comp (continuous_id.prodMk continuous_const))
  have ht : Tendsto (fun q => ‖e q - e p‖ ^ 2) (𝓝 p) (𝓝 0) := by
    have hn := seed_unit hd he
    simp only [norm_sub_sq (𝕜 := ℂ),hn,he,RCLike.re_to_complex]
    have hs : Continuous (fun q => (1:ℝ)^2 - 2*(K q p).re + 1^2) :=
      (continuous_const.sub (continuous_const.mul h)).add continuous_const
    simpa only [hd,Complex.one_re,one_pow,mul_one,show (1:ℝ)-2+1 = 0 by norm_num]
      using hs.tendsto p
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

end

#print axioms Normalized
#print axioms Normalized.diag
#print axioms Normalized.hermitian
#print axioms Normalized.continuous
#print axioms Normalized.positive
#print axioms Realization
#print axioms Realization.E
#print axioms Realization.group
#print axioms Realization.inner
#print axioms Realization.complete
#print axioms Realization.e
#print axioms Realization.continuous
#print axioms Realization.unit
#print axioms Realization.gram
#print axioms Realization.dense
#print axioms Realization.separable
#print axioms Realization.normalized
#print axioms seed_unit
#print axioms seed_continuous

end ADM.Gowdy.VolumeKol
