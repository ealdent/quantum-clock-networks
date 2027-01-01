import TorusCanonicalSwitchCandidate
/-! # A uniformly transverse yet non-isometric two-scale chart -/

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

private theorem transverse_data (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1)
    (hf : ‖⟪x,U x⟫_ℂ‖ ≤ 1/32) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I) ∧
      ∃ p : H, ‖p‖ = 1 ∧ ray U x ζ = (‖ray U x ζ‖ : ℂ) • p ∧
      1/10 ≤ ‖⟪p,U p⟫_ℂ‖ ∧ 1/2 ≤ ‖⟪p,U x⟫_ℂ‖^2 - ‖⟪p,x⟫_ℂ‖^2 := by
  obtain ⟨ζ,hζ,hh⟩ := choose_phase U hx hf
  have hz : ‖ζ‖ = 1 := by rcases hζ with rfl|rfl <;> simp
  obtain ⟨h3,h5,hl,hu⟩ := ray_bounds U hx hf hz
  let v := ray U x ζ
  have hv : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) h3
  let p := (‖v‖:ℂ)⁻¹ • v
  have hp : ‖p‖ = 1 := by
    unfold p
    rw [norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hv,inv_mul_cancel₀ hv.ne']
  have he : ray U x ζ = (‖v‖:ℂ) • p := (smul_inv_smul₀
    (Complex.ofReal_ne_zero.mpr hv.ne') v).symm
  refine ⟨ζ,hζ,p,hp,he,?_,?_⟩
  · rw [he,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at hh
    have hb : ‖v‖ ≤ 5 := h5
    by_contra! h
    have h' : ‖v‖ * (‖v‖ * ‖⟪p,U p⟫_ℂ‖) ≤ 5 * (5 * (1/10:ℝ)) := by gcongr
    linarith only [hh,h']
  · rw [he,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hv] at hl hu
    have hm : ‖v‖^2 * (‖⟪p,U x⟫_ℂ‖^2 - ‖⟪p,x⟫_ℂ‖^2) ≥
        (31/8:ℝ)^2 - (9/8:ℝ)^2 := by
      rw [mul_sub,← mul_pow,← mul_pow]
      gcongr
    by_contra! h
    have h' := mul_le_mul_of_nonneg_left h.le (sq_nonneg ‖v‖)
    have h'' := pow_le_pow_left₀ hv.le (show ‖v‖ ≤ 5 from h5) 2
    linarith only [hm,h',h'']

/-- The chart reads the late projection of the actual evolved vector and
the early complement. Its constants are independent of the Hilbert space. -/
structure Calibrated (U : H ≃ₗᵢ[ℂ] H) (x : H) (C : Chart H) : Prop where
  ray_choice : ∃ ζ : ℂ, (ζ = 1 ∨ ζ = Complex.I) ∧ ray U x ζ = (‖ray U x ζ‖:ℂ) • C.p
  late : U C.b = C.p
  separation : 1/10 ≤ ‖⟪C.b,C.p⟫_ℂ‖
  inflation : 3/2 ≤ ‖raw C.b C.p x‖^2

theorem calibrated (U : H ≃ₗᵢ[ℂ] H) (hx : ‖x‖ = 1)
    (hf : ‖⟪x,U x⟫_ℂ‖ ≤ 1/32) : ∃ C : Chart H, Calibrated U x C := by
  obtain ⟨ζ,hζ,p,hp,he,ht,hd⟩ := transverse_data U hx hf
  let b := U.symm p
  have hl : U b = p := U.apply_symm_apply p
  have ha (y : H) : ⟪b,y⟫_ℂ = ⟪p,U y⟫_ℂ := by rw [← U.inner_map_map b y,hl]
  rw [← ha] at ht hd
  have hn : ⟪b,p⟫_ℂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) ht)
  refine ⟨⟨b,p,(U.symm.norm_map _).trans hp,hp,hn⟩,⟨⟨ζ,hζ,he⟩,hl,ht,?_⟩⟩
  change 3/2 ≤ ‖raw b p x‖^2
  rw [raw_sq hp,hx]
  linarith only [hd]

variable {U : H ≃ₗᵢ[ℂ] H} {C : Chart H}

theorem Calibrated.cost (h : Calibrated U x C) : ‖undo C.b C.p‖ ≤ 21 := by
  refine (undo_bound C.hb C.hp).trans ?_
  have hh : 2 / ‖⟪C.b,C.p⟫_ℂ‖ ≤ (2:ℝ) / (1/10) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h.separation
  linarith

theorem Calibrated.branches (h : Calibrated U x C) (y : H) :
    effect C.p (raw C.b C.p y) = effect C.p (U y) ∧
    (1 - effect C.p) (raw C.b C.p y) = (1 - effect C.p) y := by
  refine ⟨?_,raw_early C.hp _ _⟩
  rw [raw_late C.hp,effect_apply,← U.inner_map_map C.b y,h.late]

#print axioms calibrated
#print axioms Calibrated.cost
#print axioms Calibrated.branches

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
