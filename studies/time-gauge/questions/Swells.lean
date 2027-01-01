import Departs

/- Which time do the questions find in the universe of Kasner? The momentum `p` with the negative square belongs to the logarithm of the volume of space, which is the operator `i ∂/∂p`. -/
namespace Swells
open MeasureTheory Kasner Departs
open scoped InnerProductSpace

/-- The state `x'` is the derivative of the state `x` with respect to the momentum of the volume. -/
def Slope {n : ℕ} (x x' : State (vol n)) : Prop := ∀ (y : Fin (n + 1) → ℝ) (p : ℝ), HasDerivAt (fun p => x (y, p)) (x' (y, p)) p

/-- The momentum of the volume as an operator. -/
noncomputable def momentum (n : ℕ) : State (vol n) →ₗ[ℂ] State (vol n) := mul (g := fun p : Momenta n => ((p.2 : ℝ) : ℂ)) (by fun_prop)

theorem slope {n : ℕ} {x x' : State (vol n)} (h : Slope x x') (t : ℝ) : Slope (flow (cone_cont n) t x) (flow (cone_cont n) t (x' + (2 * Complex.I * t) • momentum n x)) := fun y p => by
  have a : HasDerivAt (fun p : ℝ => -Complex.I * ((t * ((∑ i, y i ^ 2) - p ^ 2) : ℝ) : ℂ)) (-Complex.I * ((t * (0 - 2 * p) : ℝ) : ℂ)) p := by
    have b : HasDerivAt (fun p : ℝ => t * ((∑ i, y i ^ 2) - p ^ 2)) (t * (0 - 2 * p)) p := by
      have := ((hasDerivAt_const p (∑ i, y i ^ 2)).sub (hasDerivAt_pow 2 p)).const_mul t
      simpa using this
    exact b.ofReal_comp.const_mul _
  refine (a.cexp.mul (h y p)).congr_deriv ?_
  show _ = phase (t * cone n (y, p)) * (x' (y, p) + 2 * Complex.I * t * (((p : ℝ) : ℂ) * x (y, p)))
  unfold phase cone
  push_cast
  ring

/-- **The logarithm of the volume grows steadily.** Its mean changes in the time `t` by `-2 t` times the mean of the momentum `p`. So the time that the questions find in this universe is the one in which the logarithm of the volume changes at a
    constant rate. The volume itself then goes to zero only for `t → -∞`. -/
theorem steadily {n : ℕ} {x x' : State (vol n)} (h : Slope x x') (t : ℝ) :
    ∃ y' : State (vol n), Slope (flow (cone_cont n) t x) y' ∧ ⟪flow (cone_cont n) t x, Complex.I • y'⟫_ℂ = ⟪x, Complex.I • x'⟫_ℂ - 2 * t * ⟪x, momentum n x⟫_ℂ := by
  refine ⟨_, slope h t, ?_⟩
  rw [← map_smul, LinearIsometry.inner_map_map, smul_add, smul_smul, inner_add_right, inner_smul_right (r := Complex.I * _)]
  linear_combination (2 * t * ⟪x, momentum n x⟫_ℂ) * Complex.I_mul_I

/-- The momentum of the volume does not change. -/
theorem kept {n : ℕ} (x : State (vol n)) (t : ℝ) : ⟪flow (cone_cont n) t x, momentum n (flow (cone_cont n) t x)⟫_ℂ = ⟪x, momentum n x⟫_ℂ := by
  have : momentum n (flow (cone_cont n) t x) = flow (cone_cont n) t (momentum n x) := Kasner.ext fun p => mul_left_comm _ _ _
  rw [this, LinearIsometry.inner_map_map]

#print axioms slope
#print axioms steadily
#print axioms kept
end Swells
