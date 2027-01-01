import TorusCanonicalSwitchRaw
/-! # The exact transversality criterion and quantitative inverse bounds -/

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

/-- Dual reconstruction of the unmodified two-scale data. -/
def undo (b p : H) : H →L[ℂ] H := 1 - (⟪b,p⟫_ℂ)⁻¹ • (raw b p - 1)

theorem undo_apply (b p x : H) :
    undo b p x = x - (⟪b,p⟫_ℂ)⁻¹ • ((⟪b,x⟫_ℂ - ⟪p,x⟫_ℂ) • p) := by
  change x - (⟪b,p⟫_ℂ)⁻¹ • (raw b p x - x) = _
  rw [raw_apply,add_sub_cancel_left]

theorem raw_undo (hp : ‖p‖ = 1) (hf : ⟪b,p⟫_ℂ ≠ 0) (x : H) :
    raw b p (undo b p x) = x := by
  rw [undo_apply,map_sub,map_smul,map_smul,raw_on_end hp,raw_apply,
    smul_comm ((⟪b,p⟫_ℂ)⁻¹) (⟪b,x⟫_ℂ - ⟪p,x⟫_ℂ),inv_smul_smul₀ hf,add_sub_cancel_right]

theorem undo_raw (hp : ‖p‖ = 1) (hf : ⟪b,p⟫_ℂ ≠ 0) (x : H) :
    undo b p (raw b p x) = x := by
  have hc : Commute (raw b p) (undo b p) :=
    (Commute.one_right (raw b p)).sub_right (((Commute.refl (raw b p)).sub_right
      (Commute.one_right (raw b p))).smul_right ((⟪b,p⟫_ℂ)⁻¹))
  exact (congrArg (fun A : H →L[ℂ] H => A x) hc.eq.symm).trans (raw_undo hp hf x)

theorem reversible_iff (hp : ‖p‖ = 1) (b : H) :
    Function.Bijective (raw b p) ↔ ⟪b,p⟫_ℂ ≠ 0 :=
  ⟨fun h hz => collapse hp hz h.1,fun hf =>
    ⟨(show Function.LeftInverse (undo b p) (raw b p) from undo_raw hp hf).injective,
      (show Function.RightInverse (undo b p) (raw b p) from raw_undo hp hf).surjective⟩⟩

private theorem increment_le (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (x : H) :
    ‖(⟪b,x⟫_ℂ - ⟪p,x⟫_ℂ) • p‖ ≤ 2 * ‖x‖ := by
  rw [norm_smul,hp,mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (by simpa [hb] using norm_inner_le_norm (𝕜:=ℂ) b x)
    (by simpa [hp] using norm_inner_le_norm (𝕜:=ℂ) p x)

theorem raw_bound (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) : ‖raw b p‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [raw_apply]
  exact (norm_add_le _ _).trans (by linarith only [increment_le hb hp x])

theorem undo_bound (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    ‖undo b p‖ ≤ 1 + 2 / ‖⟪b,p⟫_ℂ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [undo_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_inv]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (increment_le hb hp x)
    (by positivity : 0 ≤ ‖⟪b,p⟫_ℂ‖⁻¹))).trans_eq ?_
  ring

theorem inverse_cost (hp : ‖p‖ = 1) {B : H →L[ℂ] H}
    (hB : ∀ y, B (raw b p y) = y) : 1 ≤ ‖B‖ * ‖⟪b,p⟫_ℂ‖ := by
  have h := B.le_opNorm (raw b p p)
  rw [hB,raw_on_end hp,norm_smul,hp,mul_one] at h
  exact h

#print axioms undo_apply
#print axioms raw_undo
#print axioms undo_raw
#print axioms reversible_iff
#print axioms raw_bound
#print axioms undo_bound
#print axioms inverse_cost

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
