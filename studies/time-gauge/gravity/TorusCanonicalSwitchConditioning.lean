import TorusCanonicalSwitchAngle
/-! # Metric normalization is distinct from normalizing the raw projections -/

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

variable [CompleteSpace H]

/-- A raw sector's squared length in the corrected metric can exceed 1.
Sectors cannot be declared orthogonal in the transported metric. -/
theorem Chart.late_length (C : Chart H) :
    (⟪effect C.p (raw C.b C.p C.b),
      C.metric (effect C.p (raw C.b C.p C.b))⟫_ℂ).re = ‖⟪C.b,C.p⟫_ℂ‖⁻¹ ^ 2 := by
  have hl : effect C.p (raw C.b C.p C.b) = C.p := by
    rw [raw_late C.hp,inner_self_eq_norm_sq_to_K,C.hb]
    simp
  have hm : undo C.b C.p C.p = (⟪C.b,C.p⟫_ℂ)⁻¹ • C.p := by
    apply ((reversible_iff C.hp C.b).mpr C.transverse).1
    rw [raw_undo C.hp C.transverse,map_smul,raw_on_end C.hp,inv_smul_smul₀ C.transverse]
  rw [hl,C.dual,hm]
  change RCLike.re ⟪_,_⟫_ℂ = _
  rw [inner_self_eq_norm_sq,norm_smul,norm_inv,C.hp,mul_one]

/-- The row which does have a unit Born interpretation in this metric. -/
theorem Chart.proper_late (C : Chart H) (x : H) :
    (⟪raw C.b C.p x,C.metric (C.move (effect C.b) (raw C.b C.p x))⟫_ℂ).re =
    ‖effect C.p (raw C.b C.p x)‖^2 := by
  rw [C.matrix,TorusRead.expectation,Complex.ofReal_re,raw_late C.hp,norm_smul,C.hp,mul_one]
  rfl

theorem Chart.condition (C : Chart H) (x : H) :
    ‖x‖^2 ≤ 9 * (⟪x,C.metric x⟫_ℂ).re := by
  have h := (raw C.b C.p).le_opNorm (undo C.b C.p x)
  rw [raw_undo C.hp C.transverse] at h
  rw [C.dual]
  change _ ≤ 9 * RCLike.re ⟪undo C.b C.p x,undo C.b C.p x⟫_ℂ
  rw [inner_self_eq_norm_sq]
  have he := h.trans (mul_le_mul_of_nonneg_right (raw_bound C.hb C.hp) (norm_nonneg _))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]

/-- Ordinary normalization of the raw data, without the dual metric. -/
def naive (b p x : H) : ℝ := ‖effect p (raw b p x)‖^2 / ‖raw b p x‖^2

omit [CompleteSpace H] in
theorem naive_formula (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    naive b p b = 1 / (2 - ‖⟪b,p⟫_ℂ‖^2) := by
  rw [naive,raw_on_start hb hp,raw_late hp,inner_self_eq_norm_sq_to_K,hb]
  simp [hp]

theorem Calibrated.metric_cap {U : H ≃ₗᵢ[ℂ] H} {C : Chart H}
    (hc : Calibrated U x C) : ‖C.metric‖ ≤ 441 := by
  refine (norm_mul_le _ _).trans ?_
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint.norm_map,← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hc.cost 2).trans_eq (by norm_num)

omit [CompleteSpace H] in
theorem Calibrated.bias {U : H ≃ₗᵢ[ℂ] H} {C : Chart H}
    (hc : Calibrated U x C) (hx : ‖x‖ = 1) :
    naive C.b C.p x + 1/6 ≤ ‖effect C.p (U x)‖^2 := by
  have hn : 1/2 ≤ ‖effect C.p (U x)‖^2 := by
    have h := hc.inflation
    rw [raw_sq C.hp,hx] at h
    rw [← (hc.branches x).1,raw_late C.hp,norm_smul,C.hp,mul_one]
    linarith only [h,sq_nonneg ‖⟪C.p,x⟫_ℂ‖]
  unfold naive
  rw [(hc.branches x).1]
  have he := div_le_div_of_nonneg_left (sq_nonneg ‖effect C.p (U x)‖)
    (by norm_num : (0:ℝ) < 3/2) hc.inflation
  linarith only [he,hn]

#print axioms Chart.late_length
#print axioms Chart.proper_late
#print axioms Chart.condition
#print axioms naive_formula
#print axioms Calibrated.metric_cap
#print axioms Calibrated.bias

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
