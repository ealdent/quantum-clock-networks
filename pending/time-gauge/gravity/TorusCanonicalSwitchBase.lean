import TorusReadBase
/-! # The obstruction to selecting a scale with an evolving projection -/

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

/-- Read the range of P after the advance U and its orthogonal complement now. -/
def splice (P : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  1 - P + P.comp U.toContinuousLinearEquiv.toContinuousLinearMap

theorem splice_apply (P : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    splice P U x = x - P x + P (U x) := rfl

variable [CompleteSpace H] {P : H →L[ℂ] H}

private theorem split_sq (hs : IsSelfAdjoint P) (hi : P * P = P) (x y : H) :
    ‖x - P x + P y‖^2 = ‖x - P x‖^2 + ‖P y‖^2 := by
  have hi' : P (P y) = P y := congrArg (fun A : H →L[ℂ] H => A y) hi
  have ho : ⟪x - P x,P y⟫_ℂ = 0 := by
    rw [inner_sub_left,show ⟪P x,P y⟫_ℂ = ⟪x,P (P y)⟫_ℂ from hs.isSymmetric x (P y),
      hi',sub_self]
  rw [norm_add_sq (𝕜:=ℂ),ho]
  simp

private theorem split_norm (hs : IsSelfAdjoint P) (hi : P * P = P) (x : H) :
    ‖x - P x‖^2 + ‖P x‖^2 = ‖x‖^2 := by
  rw [← split_sq hs hi,sub_add_cancel]

theorem splice_norm (hs : IsSelfAdjoint P) (hi : P * P = P) (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    ‖splice P U x‖^2 = ‖x‖^2 + ‖P (U x)‖^2 - ‖P x‖^2 := by
  rw [splice_apply,split_sq hs hi]
  linarith only [split_norm hs hi x]

/-- Counting the two branches with their unchanged Born rule is consistent
for every physical state exactly when the advance preserves the projector. -/
theorem splice_iff (hs : IsSelfAdjoint P) (hi : P * P = P) (U : H ≃ₗᵢ[ℂ] H) :
    (∀ x, ‖splice P U x‖ = ‖x‖) ↔ ∀ x, P (U x) = U (P x) := by
  constructor
  · intro h x
    have e (v : H) : ‖P (U v)‖^2 = ‖P v‖^2 := by
      have h1 := splice_norm hs hi U v
      rw [h v] at h1
      linarith
    have hy : P (P x) = P x := congrArg (fun A : H →L[ℂ] H => A x) hi
    have a : U (P x) = P (U (P x)) := by
      have a0 := split_norm hs hi (U (P x))
      rw [e,hy,U.norm_map] at a0
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [a0])))
    have b : P (U (x-P x)) = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [e,map_sub,hy,sub_self,norm_zero]
      norm_num
    rw [map_sub,map_sub,← a] at b
    exact sub_eq_zero.mp b
  · intro h x
    have he := splice_norm hs hi U x
    rw [h,U.norm_map,add_sub_cancel_right] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

#print axioms splice_apply
#print axioms splice_norm
#print axioms splice_iff

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
