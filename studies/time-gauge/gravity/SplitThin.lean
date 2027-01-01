import SplitThinBound

/-! # Rank-one effects on the positive-weight time labels -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

namespace ThinFrame
variable {m : ℕ} {E : Fin m → ℝ} {F : TimeFrame E}

def effect (W : ThinFrame F) (a : Fin F.n) : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ) :=
  (innerSL ℂ (W.tick a)).smulRight (W.tick a)

theorem effect_apply (W : ThinFrame F) (a : Fin F.n) (c : ℓ²(Fin m,ℂ)) :
    W.effect a c = ⟪W.tick a,c⟫_ℂ • W.tick a := rfl

theorem effect_probability (W : ThinFrame F) (a : Fin F.n) (c : ℓ²(Fin m,ℂ)) :
    ⟪c,W.effect a c⟫_ℂ = (‖⟪W.tick a,c⟫_ℂ‖^2 : ℝ) := by
  rw [effect_apply,inner_smul_right,←inner_conj_symm c (W.tick a),Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem effect_positive (W : ThinFrame F) (a : Fin F.n) :
    IsSelfAdjoint (W.effect a) ∧ ∀ c, 0 ≤ (⟪c,W.effect a c⟫_ℂ).re := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change ⟪W.effect a x,y⟫_ℂ = ⟪x,W.effect a y⟫_ℂ
    rw [effect_apply,effect_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]
  intro c
  rw [effect_probability,Complex.ofReal_re]
  exact sq_nonneg _

theorem tick_ne_zero (W : ThinFrame F) (hm : 0 < m) {a : Fin F.n} (ha : a ∈ W.active) :
    W.tick a ≠ 0 := by
  have h : 0 < ‖W.tick a‖^2 := (W.tick_norm_sq a).symm ▸
    mul_pos (Nat.cast_pos.mpr hm) ((W.mem_active a).mp ha)
  intro hz
  simp [hz] at h

theorem effect_rank (W : ThinFrame F) (hm : 0 < m) {a : Fin F.n} (ha : a ∈ W.active) :
    Module.finrank ℂ (LinearMap.range (W.effect a).toLinearMap) = 1 := by
  have ht := W.tick_ne_zero hm ha
  have he : LinearMap.range (W.effect a).toLinearMap = Submodule.span ℂ {W.tick a} := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨⟪W.tick a,x⟫_ℂ,rfl⟩
    apply Submodule.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨(⟪W.tick a,W.tick a⟫_ℂ)⁻¹ • W.tick a,?_⟩
    change W.effect a _ = W.tick a
    rw [effect_apply,inner_smul_right,inv_mul_cancel₀ (inner_self_ne_zero.mpr ht),one_smul]
  rw [he]
  exact finrank_span_singleton ht

theorem effect_sum (W : ThinFrame F) :
    ∑ a, W.effect a = (1 : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ)) := by
  apply ContinuousLinearMap.ext
  intro c
  rw [ContinuousLinearMap.sum_apply]
  exact W.reconstruct c

theorem active_effect_sum (W : ThinFrame F) :
    ∑ a ∈ W.active, W.effect a = (1 : ℓ²(Fin m,ℂ) →L[ℂ] ℓ²(Fin m,ℂ)) := by
  refine (sum_subset (subset_univ W.active) ?_).trans W.effect_sum
  intro a _ ha
  apply ContinuousLinearMap.ext
  intro c
  simp [effect_apply,W.tick_off ha]

#print axioms effect
#print axioms effect_apply
#print axioms effect_probability
#print axioms effect_positive
#print axioms tick_ne_zero
#print axioms effect_rank
#print axioms effect_sum
#print axioms active_effect_sum
end ThinFrame
end ADM.Split.Clock
