import TorusCanonicalSwitchRaw
/-! # Unitary completion preserving the late row -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {b p x y : H}

/-- A rank-one unitary completion. Our convention sets the completion to
identity on coincident rays with the same phase. -/
def rotate (b p : H) : H →L[ℂ] H :=
  1 - (1-⟪p,b⟫_ℂ)⁻¹ • effect (b-p)

theorem rotate_apply (b p x : H) :
    rotate b p x = x - ((1-⟪p,b⟫_ℂ)⁻¹ * ⟪b-p,x⟫_ℂ) • (b-p) := by
  rw [mul_smul]
  rfl

private theorem dist_inner (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    ⟪b-p,b-p⟫_ℂ = (1-⟪p,b⟫_ℂ) + (1-⟪b,p⟫_ℂ) := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hb,hp]
  norm_num
  ring

private theorem sep (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hne : b ≠ p) :
    1-⟪p,b⟫_ℂ ≠ 0 := by
  intro hz
  have h' := congrArg (conj : ℂ → ℂ) hz
  rw [map_sub,map_one,inner_conj_symm,map_zero] at h'
  have h0 := dist_inner hb hp
  rw [hz,h',add_zero,inner_self_eq_zero] at h0
  exact hne (sub_eq_zero.mp h0)

theorem rotate_self (b x : H) : rotate b b x = x := by simp [rotate_apply]

theorem rotate_target (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) : rotate b p b = p := by
  by_cases he : b = p
  · subst p
    exact rotate_self _ _
  rw [rotate_apply,inner_sub_left,inner_self_eq_norm_sq_to_K,hb]
  simp only [RCLike.ofReal_one,one_pow,inv_mul_cancel₀ (sep hb hp he),one_smul,
    sub_sub_cancel]

theorem rotate_reverse (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (x : H) :
    rotate p b (rotate b p x) = x := by
  by_cases he : b = p
  · subst p
    rw [rotate_self,rotate_self]
  have h₁ := sep hb hp he
  have h₂ := sep hp hb (Ne.symm he)
  have hv : (1-⟪b,p⟫_ℂ)⁻¹ * ⟪p-b,rotate b p x⟫_ℂ =
      (1-⟪p,b⟫_ℂ)⁻¹ * ⟪b-p,x⟫_ℂ := by
    rw [← neg_sub b p,inner_neg_left,rotate_apply,inner_sub_right,inner_smul_right,
      dist_inner hb hp]
    field_simp
    ring
  rw [rotate_apply p b,hv,rotate_apply,← neg_sub b p,smul_neg,sub_neg_eq_add,sub_add_cancel]

theorem rotate_dual (b p x y : H) : ⟪rotate b p x,y⟫_ℂ = ⟪x,rotate p b y⟫_ℂ := by
  rw [rotate_apply,rotate_apply,← neg_sub b p,inner_neg_left,smul_neg,mul_neg,neg_smul,neg_neg,
    inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    map_mul,map_inv₀,map_sub,map_one,inner_conj_symm,inner_conj_symm]
  ring

def turn (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toLinearEquiv :=
    { (rotate b p).toLinearMap with
      invFun := rotate p b
      left_inv := rotate_reverse hb hp
      right_inv := rotate_reverse hp hb }
  norm_map' x := by
    change ‖rotate b p x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),rotate_dual,rotate_reverse hb hp,inner_self_eq_norm_sq]

theorem turn_apply (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (x : H) :
    turn hb hp x = rotate b p x := rfl

theorem turn_target (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) : turn hb hp b = p :=
  rotate_target hb hp

theorem turn_late (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (x : H) :
    effect p (turn hb hp x) = effect p (raw b p x) := by
  have he := (turn hb hp).inner_map_map b x
  rw [turn_target] at he
  rw [raw_late hp,effect_apply,he]

#print axioms rotate_apply
#print axioms rotate_self
#print axioms rotate_target
#print axioms rotate_reverse
#print axioms rotate_dual
#print axioms turn_apply
#print axioms turn_target
#print axioms turn_late

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
