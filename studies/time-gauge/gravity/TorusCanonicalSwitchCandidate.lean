import TorusCanonicalSwitchDual
/-! # Two explicit late gravitational rays avoid a singular switch -/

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

/-- A ray before normalization. Only phases 1 and i are needed. -/
def ray (U : H ≃ₗᵢ[ℂ] H) (x : H) (ζ : ℂ) := (4:ℂ) • U x + ζ • x

private theorem ray_coeff (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1) (ζ : ℂ) :
    ⟪ray U x ζ,U (ray U x ζ)⟫_ℂ =
      16 * ⟪x,U x⟫_ℂ + 4 * ζ + 4 * conj ζ * ⟪x,U (U x)⟫_ℂ + conj ζ * ζ * ⟪x,U x⟫_ℂ := by
  unfold ray
  rw [map_add,map_smul,map_smul]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    U.inner_map_map,inner_self_eq_norm_sq_to_K,hx]
  norm_num [map_ofNat]
  ring

private theorem ray_identity (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1) :
    ⟪ray U x 1,U (ray U x 1)⟫_ℂ -
      Complex.I * ⟪ray U x Complex.I,U (ray U x Complex.I)⟫_ℂ =
      8 + 17 * (1-Complex.I) * ⟪x,U x⟫_ℂ := by
  rw [ray_coeff U hx,ray_coeff U hx,map_one,Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem choose_phase (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1)
    (hf : ‖⟪x,U x⟫_ℂ‖ ≤ 1/32) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I) ∧ 3 ≤ ‖⟪ray U x ζ,U (ray U x ζ)⟫_ℂ‖ := by
  have ht : ‖1-Complex.I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  have hb : ‖(17:ℂ) * (1-Complex.I) * ⟪x,U x⟫_ℂ‖ ≤ 17 * 2 * (1/32:ℝ) := by
    rw [norm_mul,norm_mul]
    gcongr
    norm_num
  have ha := norm_sub_norm_le (8:ℂ) (-(17 * (1-Complex.I) * ⟪x,U x⟫_ℂ))
  rw [norm_neg,sub_neg_eq_add,← ray_identity U hx] at ha
  have hn := ha.trans (norm_sub_le _ _)
  rw [norm_mul Complex.I,Complex.norm_I,one_mul] at hn
  norm_num at hn hb
  by_cases h : 3 ≤ ‖⟪ray U x 1,U (ray U x 1)⟫_ℂ‖
  · exact ⟨1,Or.inl rfl,h⟩
  · exact ⟨Complex.I,Or.inr rfl,by linarith only [h,hb,hn]⟩

theorem ray_bounds (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1)
    (hf : ‖⟪x,U x⟫_ℂ‖ ≤ 1/32) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    3 ≤ ‖ray U x ζ‖ ∧ ‖ray U x ζ‖ ≤ 5 ∧
    31/8 ≤ ‖⟪ray U x ζ,U x⟫_ℂ‖ ∧ ‖⟪ray U x ζ,x⟫_ℂ‖ ≤ 9/8 := by
  unfold ray
  have h1 := norm_sub_norm_le ((4:ℂ) • U x) (-(ζ • x))
  have h2 := norm_add_le ((4:ℂ) • U x) (ζ • x)
  rw [sub_neg_eq_add,norm_neg] at h1
  norm_num [norm_smul,U.norm_map,hζ,hx] at h1 h2
  refine ⟨by linarith only [h1],h2,?_,?_⟩
  · rw [inner_add_left,inner_smul_left,inner_smul_left,U.inner_map_map,
      inner_self_eq_norm_sq_to_K,hx]
    have h := norm_sub_norm_le (4:ℂ) (-(conj ζ * ⟪x,U x⟫_ℂ))
    rw [norm_neg,sub_neg_eq_add,norm_mul,RCLike.norm_conj,hζ] at h
    norm_num [map_ofNat] at h ⊢
    linarith only [h,hf]
  · rw [inner_add_left,inner_smul_left,inner_smul_left,inner_self_eq_norm_sq_to_K,hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_inner_symm]
    norm_num [hζ]
    linarith only [hf]

#print axioms choose_phase
#print axioms ray_bounds

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
