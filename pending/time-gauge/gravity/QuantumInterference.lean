import QuantumTest

/-! # A bounded two-outcome measurement compressed to a physical subspace

For isometric inclusion j and an ambient unitary U, the success operator
is B†B with B=(j+Uj)/2. It acts in the physical space even if the
ambient unitary alone would take states outside that subspace.
-/
noncomputable section
namespace ADM.Binary
open scoped InnerProductSpace
set_option maxHeartbeats 850000

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (j : F →ₗᵢ[ℂ] E) (U : E ≃ₗᵢ[ℂ] E)

def splitter : F →L[ℂ] E :=
  (1/2:ℂ) • (j.toContinuousLinearMap +
    U.toLinearIsometry.toContinuousLinearMap.comp j.toContinuousLinearMap)

omit [CompleteSpace E] [CompleteSpace F] in
theorem splitter_apply (x : F) :
    splitter j U x = (1/2:ℂ) • (j x + U (j x)) := rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem splitter_bound (x : F) : ‖splitter j U x‖ ≤ ‖x‖ := by
  rw [splitter_apply,norm_smul,norm_div,norm_one,Complex.norm_two]
  have h := norm_add_le (j x) (U (j x))
  rw [U.norm_map,j.norm_map] at h
  linarith

def test : F →ₗ[ℂ] F :=
  ((splitter j U).adjoint.comp (splitter j U)).toLinearMap

theorem test_inner (x y : F) :
    ⟪x,test j U y⟫_ℂ = ⟪splitter j U x,splitter j U y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (splitter j U) x (splitter j U y)

theorem test_prob (x : F) : prob (test j U) x = ‖splitter j U x‖^2 := by
  rw [prob,test_inner]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem test_effect : Effect (test j U) := by
  intro x
  rw [test_prob]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (splitter_bound j U x) 2⟩

theorem test_rule {x : F} (hx : ‖x‖ = 1) :
    prob (test j U) x = (1+(⟪j x,U (j x)⟫_ℂ).re)/2 := by
  rw [test_prob,splitter_apply,norm_smul,norm_div,norm_one,Complex.norm_two,mul_pow,
    norm_add_sq (𝕜 := ℂ),U.norm_map,j.norm_map,hx]
  change (1/2:ℝ)^2 * (1^2+2*(⟪j x,U (j x)⟫_ℂ).re+1^2) = _
  ring

#print axioms splitter_bound
#print axioms test_inner
#print axioms test_effect
#print axioms test_rule
end ADM.Binary
