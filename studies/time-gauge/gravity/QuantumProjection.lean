import QuantumBias

/-! # The optimal projector can respect every common symmetry -/
noncomputable section
namespace ADM.Binary
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def project (w : E) : E →ₗ[ℂ] E :=
  ((‖w‖^2 : ℝ) : ℂ)⁻¹ • ((innerSL ℂ w).toLinearMap.smulRight w)

theorem project_apply (w x : E) :
    project w x = (⟪w,x⟫_ℂ / ((‖w‖^2:ℝ):ℂ)) • w := by
  rw [div_eq_mul_inv,mul_comm,← smul_smul]
  rfl

theorem project_prob (w x : E) : prob (project w) x = ‖⟪w,x⟫_ℂ‖^2 / ‖w‖^2 := by
  rw [prob,project_apply,inner_smul_right,← inner_conj_symm x w,
    div_mul_eq_mul_div,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_div,
    Complex.ofReal_re]

theorem projection (w : E) : Effect (project w) := by
  intro x
  rw [project_prob]
  refine ⟨by positivity,?_⟩
  by_cases hw : w = 0
  · simp [hw]
  · apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr
    have hl := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) w x) 2
    rwa [mul_pow,mul_comm (‖w‖^2)] at hl

theorem project_sq (w x : E) : project w (project w x) = project w x := by
  by_cases hw : w = 0
  · simp [hw,project_apply]
  · have hn := (norm_pos_iff.mpr hw).ne'
    have he : ⟪w,w⟫_ℂ = ((‖w‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
    rw [project_apply,project_apply w x,inner_smul_right,he,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn))]

def Preserves (x y : E) (A : E →ₗ[ℂ] E) : Prop :=
  ∀ U : E ≃ₗᵢ[ℂ] E, U x = x → U y = y → ∀ z, U (A z) = A (U z)

theorem project_preserves {x y : E} (a b : ℝ) (c : ℂ) :
    Preserves x y (project (blend a b x (c • y))) := by
  intro U hx hy z
  have hu : U (blend a b x (c • y)) = blend a b x (c • y) := by
    rw [blend,map_add,map_smul,map_smul,map_smul,hx,hy]
  have hi := U.inner_map_map (blend a b x (c • y)) z
  rw [hu] at hi
  rw [project_apply,project_apply,map_smul,hu,hi]

#print axioms project_prob
#print axioms projection
#print axioms project_sq
#print axioms project_preserves
end ADM.Binary
