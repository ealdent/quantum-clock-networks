import TorusCanonicalSwitchBase
/-! # Exact branch amplitudes and singularity of the rank-one switch -/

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

/-- b is the launch representative of the unit late vector p. -/
def raw (b p : H) : H →L[ℂ] H :=
  1 + (innerSL ℂ b - innerSL ℂ p).smulRight p

theorem raw_apply (b p x : H) : raw b p x = x + (⟪b,x⟫_ℂ - ⟪p,x⟫_ℂ) • p := rfl

theorem raw_splice (b : H) (U : H ≃ₗᵢ[ℂ] H) : raw b (U b) = splice (effect (U b)) U := by
  ext x
  rw [raw_apply,splice_apply,effect_apply,effect_apply,U.inner_map_map,sub_smul]
  abel

theorem raw_late (hp : ‖p‖ = 1) (b x : H) : effect p (raw b p x) = ⟪b,x⟫_ℂ • p := by
  rw [effect_apply,raw_apply,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hp]
  simp

theorem raw_early (hp : ‖p‖ = 1) (b x : H) :
    (1 - effect p) (raw b p x) = (1 - effect p) x := by
  change raw b p x - effect p (raw b p x) = x - effect p x
  rw [raw_late hp,raw_apply,effect_apply,sub_smul]
  abel

theorem raw_sq (hp : ‖p‖ = 1) (b x : H) :
    ‖raw b p x‖^2 = ‖x‖^2 + ‖⟪b,x⟫_ℂ‖^2 - ‖⟪p,x⟫_ℂ‖^2 := by
  have ho : ⟪x - effect p x,p⟫_ℂ = 0 := by
    rw [inner_sub_left,effect_apply,inner_smul_left,inner_self_eq_norm_sq_to_K,hp,inner_conj_symm]
    simp
  have he : raw b p x = x - effect p x + ⟪b,x⟫_ℂ • p := by
    rw [raw_apply,effect_apply,sub_smul]
    abel
  have hh := norm_add_sq (𝕜:=ℂ) (x - effect p x) (effect p x)
  rw [sub_add_cancel,show ⟪x-effect p x,effect p x⟫_ℂ = 0 by
    rw [effect_apply p x,inner_smul_right]; simpa [effect_apply] using
      congrArg (fun z : ℂ => ⟪p,x⟫_ℂ * z) ho,effect_apply,norm_smul,hp] at hh
  rw [he,norm_add_sq (𝕜:=ℂ),inner_smul_right,ho,norm_smul,hp]
  simp only [mul_zero,map_zero,mul_one,add_zero] at hh ⊢
  rw [effect_apply]
  linarith only [hh]

theorem raw_on_start (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    ‖raw b p b‖^2 = 2 - ‖⟪b,p⟫_ℂ‖^2 := by
  rw [raw_sq hp,inner_self_eq_norm_sq_to_K,hb,norm_inner_symm]
  norm_num

theorem raw_on_end (hp : ‖p‖ = 1) (b : H) : raw b p p = ⟪b,p⟫_ℂ • p := by
  rw [raw_apply,inner_self_eq_norm_sq_to_K,hp,sub_smul]
  simp

theorem collapse (hp : ‖p‖ = 1) (hz : ⟪b,p⟫_ℂ = 0) :
    ¬Function.Injective (raw b p) := by
  intro h
  have he : raw b p p = raw b p 0 := by rw [raw_on_end hp,hz,zero_smul,map_zero]
  have hh := h he
  rw [hh,norm_zero] at hp
  exact zero_ne_one hp

#print axioms raw_apply
#print axioms raw_splice
#print axioms raw_late
#print axioms raw_early
#print axioms raw_sq
#print axioms raw_on_start
#print axioms raw_on_end
#print axioms collapse

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
