import GowdyVolumeTraceOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Moving thresholds and changing input vectors

The product rule separates the local density term from the two terms due
to motion of the states. The input bands can be independent. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

private theorem normed_smul (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousSMul ℝ F := inferInstance

private theorem scalar_action {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ContinuousSMul ℝ (H →L[ℂ] H) := normed_smul (H →L[ℂ] H)

attribute [local instance] scalar_action

private theorem apply_curve {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B : ℝ → H →L[ℂ] H} {D : H →L[ℂ] H} {y : ℝ → H} {y' : H}
    {t : ℝ} (hB : HasDerivAt B D t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun u => B u (y u)) (D (y t) + B t y') t := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt t hB
  exact h.clm_apply hy

variable {S : ℝ} {f g : ℝ → Kin E} {f' g' : Kin E}
  {t b : ℝ} {a : ℝ → ℝ}

private theorem reparametrize {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {F : ℝ → D} {z : D} (h : HasDerivAt F z (a t)) (ha : HasDerivAt a b t) :
    HasDerivAt (F ∘ a) (b • z) t := h.scomp t ha

theorem moving_pair (R S : ℝ) (C : E →L[ℂ] E) (ha : HasDerivAt a b t)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u => ⟪f u,effect R S C (a u) (g u)⟫_ℂ)
      (b • ⟪T R (a t) (f t),C (T S (a t) (g t))⟫_ℂ +
        ⟪f t,effect R S C (a t) g'⟫_ℂ + ⟪f',effect R S C (a t) (g t)⟫_ℂ) t := by
  have hd := reparametrize (D := Kin E →L[ℂ] Kin E) (F := effect R S C)
    (effect_derivative R S C (a t)) ha
  have h := hf.inner ℂ (apply_curve hd hg)
  simp only [Function.comp_apply,ContinuousLinearMap.smul_apply,inner_add_right,
    inner_smul_right_eq_smul,density_inner] at h
  exact h

theorem moving_readout (C : E →L[ℂ] E) (ha : HasDerivAt a b t)
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hR : ∀ᶠ u in 𝓝 t, Band R (f u)) (hS : ∀ᶠ u in 𝓝 t, Band S (g u)) :
    HasDerivAt (fun u => ⟪event (measurableSet_Iic (a := a u)) (fourier (f u)),
        C.compLp (event (measurableSet_Iic (a := a u)) (fourier (g u)))⟫_ℂ)
      (b • ⟪T R (a t) (f t),C (T S (a t) (g t))⟫_ℂ +
        ⟪f t,effect R S C (a t) g'⟫_ℂ + ⟪f',effect R S C (a t) (g t)⟫_ℂ) t := by
  apply (moving_pair R S C ha hf hg).congr_of_eventuallyEq
  filter_upwards [hR,hS] with u h₁ h₂
  rw [effect_inner,h₁.cut_eq,h₂.cut_eq]

#print axioms moving_pair
#print axioms moving_readout

end ADM.Gowdy.VolumeTrace
