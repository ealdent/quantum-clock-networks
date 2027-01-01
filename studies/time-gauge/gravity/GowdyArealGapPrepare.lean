import GowdyArealGapBase

/-! # Embedding a single positive-energy test in the full packet space

The two sign channels can have arbitrary and different log-scale
amplitudes. Only their combined L² norm is normalized. The test vector
is the same in energy coordinates at every scale and for both signs. -/

noncomputable section
namespace ADM.Gowdy.ArealGap
open Filter History MeasureTheory ArealEnergy ArealFourier ArealHardy ArealCovariant
open ArealHilbert (mass_pos)
open ArealReadout (position position_ae)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def prepare (g : Bool → Weyl.H) (y : Kin E) : Packet E :=
  restore true (tensor (g true) y) + restore false (tensor (g false) y)

theorem channel_prepare (σ : Bool) (g : Bool → Weyl.H) (y : Kin E) :
    channel σ (prepare g y) = tensor (g σ) (pos y) := by
  rw [prepare,channel_restore_sum σ (fun s => tensor (g s) y)]
  apply Lp.ext
  filter_upwards [channel_restore_ae σ (tensor (g σ) y),tensor_ae (g σ) y,
    tensor_ae (g σ) (pos y)] with ℓ h₁ h₂ h₃
  rw [h₁,h₂,h₃,map_smul]

theorem prepare_norm_sq (g : Bool → Weyl.H) (y : Kin E) :
    ‖prepare g y‖^2 = (‖g true‖^2 + ‖g false‖^2) * ‖pos y‖^2 := by
  rw [← channel_norm,channel_prepare,channel_prepare,tensor_norm,tensor_norm,mul_pow,mul_pow,
    add_mul]

theorem prepare_norm {g : Bool → Weyl.H} (hg : ‖g true‖^2 + ‖g false‖^2 = 1) (y : Kin E) :
    ‖prepare g y‖ = ‖pos y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),prepare_norm_sq,hg,one_mul]

theorem prepare_inner {g : Bool → Weyl.H} (hg : ‖g true‖^2 + ‖g false‖^2 = 1)
    (y z : Kin E) : ⟪prepare g y,prepare g z⟫_ℂ = ⟪pos y,pos z⟫_ℂ := by
  rw [← channel_inner,channel_prepare,channel_prepare,channel_prepare,channel_prepare,
    tensor_inner,tensor_inner,← add_mul,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow,← RCLike.ofReal_pow,← RCLike.ofReal_add,hg,RCLike.ofReal_one,one_mul]

theorem channel_ext {x y : Packet E} (h : ∀ σ, channel σ x = channel σ y) : x = y := by
  rw [← ArealCovariant.reconstruct x,← ArealCovariant.reconstruct y,h true,h false]

theorem prepare_sub (g : Bool → Weyl.H) (y z : Kin E) :
    prepare g (y-z) = prepare g y - prepare g z := by
  apply channel_ext
  intro σ
  rw [map_sub,channel_prepare,channel_prepare,channel_prepare,map_sub]
  apply Lp.ext
  filter_upwards [tensor_ae (g σ) (pos y - pos z),
    Lp.coeFn_sub (tensor (g σ) (pos y)) (tensor (g σ) (pos z)),
    tensor_ae (g σ) (pos y),tensor_ae (g σ) (pos z)] with ℓ h h₁ h₂ h₃
  rw [h,h₁,Pi.sub_apply,h₂,h₃,smul_sub]

variable [CompleteSpace E] {S : Set ℝ}

theorem effect_prepare (hS : MeasurableSet S) (g : Bool → Weyl.H) (y : Kin E) :
    effect hS (prepare g y) = prepare g (compress hS y) := by
  apply channel_ext
  intro σ
  rw [channel_prepare,pos_eq (compress_positive hS y)]
  apply Lp.ext
  refine (channel_effect_ae σ hS (prepare g y)).trans ?_
  rw [channel_prepare]
  filter_upwards [tensor_ae (g σ) (pos y),tensor_ae (g σ) (compress hS y)] with ℓ h₁ h₂
  rw [h₁,h₂,map_smul,compress_apply hS (pos_positive y)]
  rfl

theorem effect_defect_prepare (hS : MeasurableSet S) (g : Bool → Weyl.H) (y : Kin E) :
    effect hS (prepare g y) - effect hS (effect hS (prepare g y)) =
      prepare g (compress hS y - compress hS (compress hS y)) := by
  rw [effect_prepare,effect_prepare,prepare_sub]

theorem effect_defect_mean (hS : MeasurableSet S) {g : Bool → Weyl.H}
    (hg : ‖g true‖^2 + ‖g false‖^2 = 1) {y : Kin E} (hy : Positive y) :
    (⟪prepare g y,effect hS (prepare g y) - effect hS (effect hS (prepare g y))⟫_ℂ).re =
      ‖neg (read hS y)‖^2 := by
  rw [effect_defect_prepare,prepare_inner hg,pos_eq hy,map_sub,
    pos_eq (compress_positive _ _),pos_eq (compress_positive _ _),compress_defect hS hy]

#print axioms prepare
#print axioms channel_prepare
#print axioms prepare_norm_sq
#print axioms prepare_norm
#print axioms prepare_inner
#print axioms channel_ext
#print axioms prepare_sub
#print axioms effect_prepare
#print axioms effect_defect_prepare
#print axioms effect_defect_mean

end ADM.Gowdy.ArealGap
