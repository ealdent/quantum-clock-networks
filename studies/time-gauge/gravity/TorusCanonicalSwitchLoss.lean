import TorusCanonicalSwitchTurn
/-! # How conserving norm changes the complementary branch -/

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

/-- This norm is the early-row change for every unitary retaining the late row. -/
theorem early_loss (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    ‖(1-effect p) (raw b p b)‖^2 = 1 - ‖⟪b,p⟫_ℂ‖^2 := by
  rw [raw_early hp]
  have he : ⟪b,effect p b⟫_ℂ = (↑(‖⟪p,b⟫_ℂ‖^2):ℂ) := TorusRead.expectation _ _
  change ‖b - effect p b‖^2 = _
  rw [norm_sub_sq (𝕜:=ℂ),he,effect_apply,norm_smul,hb,hp,norm_inner_symm b p]
  rw [show RCLike.re (↑(‖⟪p,b⟫_ℂ‖^2):ℂ) = ‖⟪p,b⟫_ℂ‖^2 from Complex.ofReal_re _]
  ring

theorem completion_early {W : H ≃ₗᵢ[ℂ] H} (hb : ‖b‖ = 1) (hp : ‖p‖ = 1)
    (hl : effect p (W b) = effect p (raw b p b)) : (1-effect p) (W b) = 0 := by
  have hz : ⟪p,W b⟫_ℂ = 1 := by
    have h := congrArg (fun y : H => ⟪p,y⟫_ℂ) hl
    rw [raw_late hp,effect_apply] at h
    change ⟪p,⟪p,W b⟫_ℂ • p⟫_ℂ = ⟪p,⟪b,b⟫_ℂ • p⟫_ℂ at h
    rw [inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K,hp,hb] at h
    simpa using h
  have he : W b = p := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq (𝕜:=ℂ),W.norm_map,hb,hp,← inner_conj_symm,hz]
    norm_num
  rw [he]
  change p - effect p p = _
  rw [effect_apply,inner_self_eq_norm_sq_to_K,hp]
  simp

/-- The unitary completion asymptotically fixes any early state perpendicular
to b whose overlap with p vanishes. -/
theorem turn_bound (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hx : ⟪b,x⟫_ℂ = 0)
    (hf : ‖⟪p,b⟫_ℂ‖ ≤ 1/2) : ‖turn hb hp x - x‖ ≤ 4 * ‖⟪p,x⟫_ℂ‖ := by
  have hn : 1/2 ≤ ‖1 - ⟪p,b⟫_ℂ‖ := by
    have ha := norm_sub_norm_le (1:ℂ) ⟪p,b⟫_ℂ
    rw [norm_one] at ha
    linarith
  have hi : (‖1 - ⟪p,b⟫_ℂ‖)⁻¹ ≤ 2 :=
    (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hn) (by norm_num)).mpr (by simpa using hn)
  have hd : ‖b-p‖ ≤ 2 := (norm_sub_le b p).trans (by rw [hb,hp]; norm_num)
  rw [turn_apply,rotate_apply,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,norm_mul,
    norm_inv,inner_sub_left,hx,zero_sub,norm_neg]
  calc
    _ ≤ 2 * ‖⟪p,x⟫_ℂ‖ * 2 := by gcongr
    _ = _ := by ring

#print axioms early_loss
#print axioms completion_early
#print axioms turn_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
