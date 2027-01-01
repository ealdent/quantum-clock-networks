import TorusCanonicalSwitchControl
/-! # Uniform compression of the time signal by a two-step unitary completion -/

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

variable {q : H} [CompleteSpace H] {K : H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem orthogonal_split (hq : ‖q‖ = 1) (hy : ‖y‖ = 1) :
    ⟪q,y-effect q y⟫_ℂ = 0 ∧ ‖y-effect q y‖ ≤ 1 := by
  constructor
  · rw [inner_sub_right,effect_apply,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]
    simp
  · have he : ⟪y,effect q y⟫_ℂ = (↑(‖⟪q,y⟫_ℂ‖^2):ℂ) := TorusRead.expectation _ _
    have hh := norm_sub_sq (𝕜:=ℂ) y (effect q y)
    rw [he,hy,show RCLike.re (↑(‖⟪q,y⟫_ℂ‖^2):ℂ) = ‖⟪q,y⟫_ℂ‖^2 from
      Complex.ofReal_re _,effect_apply,norm_smul,hq] at hh
    rw [effect_apply]
    nlinarith only [hh,sq_nonneg ‖⟪q,y⟫_ℂ‖]

private theorem output_bound (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hy : ‖y‖ = 1)
    (hsep : ‖⟪p,q⟫_ℂ‖ ≤ 1/2) (hs : IsSelfAdjoint K) (r : ℝ) :
    ‖K (turn hq hp y) - (r:ℂ) • (⟪q,y⟫_ℂ • p)‖ ≤
    3 * ‖K y‖ + 5 * ‖K q‖ + 5 * ‖K p - (r:ℂ) • p‖ := by
  have hz : ‖⟪q,y⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans_eq (by rw [hq,hy,one_mul])
  have hg (v : H) : ‖⟪q,y⟫_ℂ • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  obtain ⟨ho,hn⟩ := orthogonal_split hq hy
  have he := second_control hp hq hn ho hsep hs r
  have ha : ‖K (y-effect q y)‖ ≤ ‖K y‖ + ‖K q‖ := by
    rw [effect_apply,map_sub,map_smul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hg _))
  have hid : K (turn hq hp y) - (r:ℂ) • (⟪q,y⟫_ℂ • p) =
      K (turn hq hp (y-effect q y)) + ⟪q,y⟫_ℂ • (K p - (r:ℂ) • p) := by
    rw [effect_apply,map_sub,map_smul,turn_target,map_sub,map_smul,smul_sub,smul_comm]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans (by
    linarith only [he,ha,hg (K p - (r:ℂ) • p)])

theorem transfer (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (ho : ⟪q,b⟫_ℂ = 0) (hsep : ‖⟪p,q⟫_ℂ‖ ≤ 1/2) (hs : IsSelfAdjoint K)
    (hk : ‖K q‖ ≤ ‖K b‖) (r : ℝ) :
    let V := (turn hb hq).trans (turn hq hp)
    ‖V.symm (K (V x)) - (r:ℂ) • effect b x‖ ≤
      3 * ‖K x‖ + 17 * ‖K b‖ + 5 * ‖K p - (r:ℂ) • p‖ := by
  intro V
  have hh := (turn hb hq).inner_map_map b x
  rw [turn_target] at hh
  have ha := output_bound hp hq (((turn hb hq).norm_map x).trans hx) hsep hs r
  rw [hh] at ha
  have hV : V b = p := by unfold V;rw [LinearIsometryEquiv.trans_apply,turn_target,turn_target]
  rw [← V.norm_map (_-_),map_sub,LinearIsometryEquiv.apply_symm_apply,map_smul,
    effect_apply,map_smul,hV]
  exact ha.trans (by linarith only [first_control hb hq hx ho K,hk])

theorem transfer_of_eq (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (ho : ⟪q,b⟫_ℂ = 0) (hsep : ‖⟪p,q⟫_ℂ‖ ≤ 1/2) (hs : IsSelfAdjoint K)
    (hk : ‖K q‖ ≤ ‖K b‖) (r : ℝ) (V : H ≃ₗᵢ[ℂ] H)
    (hV : V = (turn hb hq).trans (turn hq hp)) :
    ‖V.symm (K (V x)) - (r:ℂ) • effect b x‖ ≤
      3 * ‖K x‖ + 17 * ‖K b‖ + 5 * ‖K p - (r:ℂ) • p‖ := by
  subst V
  exact transfer hb hp hq hx ho hsep hs hk r

#print axioms transfer
#print axioms transfer_of_eq

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
