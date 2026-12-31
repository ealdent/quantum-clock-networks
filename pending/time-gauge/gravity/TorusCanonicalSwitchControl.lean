import TorusCanonicalSwitchTurn
/-! # Quantitative meter control through one rank-one completion -/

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

variable {q : H} {r : ℝ} {K : H →L[ℂ] H}

private theorem coeff (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ ≤ 1)
    (ho : ⟪q,x⟫_ℂ = 0) (hsep : ‖⟪p,q⟫_ℂ‖ ≤ 1/2) :
    ∃ d : ℂ, turn hq hp x = x - d • (q-p) ∧ ‖d‖ ≤ 2 * ‖⟪p,x⟫_ℂ‖ ∧ ‖d‖ ≤ 2 := by
  have hn : 1/2 ≤ ‖1 - ⟪p,q⟫_ℂ‖ := by
    have ha := norm_sub_norm_le (1:ℂ) ⟪p,q⟫_ℂ
    rw [norm_one] at ha
    linarith
  have hi : ‖1 - ⟪p,q⟫_ℂ‖⁻¹ ≤ 2 :=
    (inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hn) (by norm_num)).mpr (by simpa using hn)
  refine ⟨_,(rotate_apply q p x),?_⟩
  have h1 : ‖⟪p,x⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rwa [hp,one_mul])
  rw [norm_mul,norm_inv,inner_sub_left,ho,zero_sub,norm_neg]
  exact ⟨by gcongr, (mul_le_of_le_one_right (by positivity) h1).trans hi⟩

theorem first_control (hb : ‖b‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1)
    (ho : ⟪q,b⟫_ℂ = 0) (K : H →L[ℂ] H) :
    ‖K (turn hb hq x)‖ ≤ ‖K x‖ + 2 * (‖K b‖ + ‖K q‖) := by
  have hd : ‖(1-⟪q,b⟫_ℂ)⁻¹ * ⟪b-q,x⟫_ℂ‖ ≤ 2 := by
    rw [ho,sub_zero,inv_one,one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,mul_one]
    exact (norm_sub_le _ _).trans (by rw [hb,hq]; norm_num)
  rw [turn_apply,rotate_apply,map_sub,map_smul,map_sub]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul]
  exact mul_le_mul hd (norm_sub_le _ _) (norm_nonneg _) (by norm_num)

variable [CompleteSpace H]

private theorem mixed (hs : IsSelfAdjoint K) (hp : ‖p‖ = 1) (hx : ‖x‖ ≤ 1) (r : ℝ) :
    |r| * ‖⟪p,x⟫_ℂ‖ ≤ ‖K x‖ + ‖K p - (r:ℂ) • p‖ := by
  have he : (r:ℂ) * ⟪p,x⟫_ℂ = ⟪p,K x⟫_ℂ - ⟪K p - (r:ℂ) • p,x⟫_ℂ := by
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,
      show ⟪K p,x⟫_ℂ = ⟪p,K x⟫_ℂ from hs.isSymmetric p x]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [hp,one_mul])
  · exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- Unlike division by a spectral gap, this estimate is uniform down to
zero delay. The time signal itself multiplies the overlap to control. -/
theorem second_control (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ ≤ 1)
    (ho : ⟪q,x⟫_ℂ = 0) (hsep : ‖⟪p,q⟫_ℂ‖ ≤ 1/2) (hs : IsSelfAdjoint K) (r : ℝ) :
    ‖K (turn hq hp x)‖ ≤ 3 * ‖K x‖ + 2 * ‖K q‖ + 4 * ‖K p - (r:ℂ) • p‖ := by
  obtain ⟨d,hd,h1,h2⟩ := coeff hp hq hx ho hsep
  have he : ‖K p‖ ≤ ‖K p - (r:ℂ) • p‖ + |r| := by
    have h := norm_sub_norm_le (K p) ((r:ℂ) • p)
    rw [norm_smul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  rw [hd,map_sub,map_smul,map_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  have hh := mul_le_mul_of_nonneg_left ((norm_sub_le (K q) (K p)).trans
    (add_le_add le_rfl he)) (norm_nonneg d)
  linarith only [hh,mixed hs hp hx r,mul_le_mul_of_nonneg_right h1 (abs_nonneg r),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (K q)),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg (K p - (r:ℂ) • p))]

#print axioms first_control
#print axioms second_control

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
