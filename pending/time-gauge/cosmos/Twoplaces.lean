import Beginnings

/- **Two places with sizes and fields: the equation for both places together has states near every point, in a region that does not depend on `K`.**

The model has two places `x = 0, 1`. Each place has a size `a_x` and a field `f_x`, and a clock with the energy `E_x`. The equation without time for both places together is

`∑_x [K⁻² (-∂²/∂a_x² + ∂²/∂f_x²) - exp (4 a_x) (f_0 - f_1)² - 2 K⁻¹ E_x] Ψ = 0`.

**What is proved.** The coefficients of this equation are given by series of powers near every point, at every radius (`near_pot`). So `Beginnings` applies at every point `q₀`: there is a radius `R > 0` such that for every `K > 0` and every pair of vectors `w₀`, `w₁` a state solves the equation in the ball of radius `R` around `q₀`, is `w₀` on the plane `f_0 = f_0 (q₀)` and has the slope `w₁` along `f_0` there (`states`). So there is a state that is not zero at `q₀` (`not_zero`). The same holds with waves at the start (`waves`). The equation of `Strongweak.Solves` with these coefficients is the equation above (`plain`).

**What this does not show.** This is one equation for both places together. Nothing is said about one equation for each place. Only a region near one point is treated, and nothing is said about the size of the state away from the start. The lattice of `Latticegravity` is not treated: its coefficients have the inverse of the metric and the root of its determinant, and quotients and roots of series of powers are not in `Beginnings`. -/
namespace Twoplaces
open Beginnings Strongweak

/-- The variables: the size `Sum.inl x` and the field `Sum.inr x` of each of the two places. -/
abbrev Var : Type := Fin 2 ⊕ Fin 2

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The metric: minus one for the sizes and one for the fields. -/
def metric (_ : Var → ℝ) (i j : Var) : ℝ := if i = j then (if i.isLeft then -1 else 1) else 0

/-- The potential `∑_x exp (4 a_x) (f_0 - f_1)²`. -/
noncomputable def pot (q : Var → ℝ) : ℝ := ∑ x : Fin 2, Real.exp (4 * q (Sum.inl x)) * ((q (Sum.inr 0) - q (Sum.inr 1)) * (q (Sum.inr 0) - q (Sum.inr 1)))

/-- The energy of the clocks of both places. -/
def clock (E : Fin 2 → W →L[ℂ] W) (_ : Var → ℝ) : W →L[ℂ] W := ∑ x, E x

/-- The potential is given by a series of powers near every point, at every radius. -/
theorem near_pot (q₀ : Var → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : Near pot q₀ ρ :=
  near_sum Finset.univ fun x _ => near_mul hρ (near_exp (Sum.inl x) 4 q₀ hρ)
    (near_mul hρ (near_sub (near_coord _ q₀ ρ) (near_coord _ q₀ ρ)) (near_sub (near_coord _ q₀ ρ) (near_coord _ q₀ ρ)))

/-- **The equation for both places together has a state for every constant start, near every point, in a region that does not depend on `K`.** On the plane `f_0 = f_0 (q₀)` the state is the vector `w₀` and its slope along `f_0` is the vector `w₁`. -/
theorem states [CompleteSpace W] (E : Fin 2 → W →L[ℂ] W) (q₀ : Var → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ w₀ w₁ : W,
      ∃ (Ψ : (Var → ℝ) → W) (Ψ₁ : Var → (Var → ℝ) → W) (Ψ₂ : Var → Var → (Var → ℝ) → W), Solves (Metric.ball q₀ R) K metric 0 0 0 0 pot (clock E) Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q (Sum.inr 0) = q₀ (Sum.inr 0) → Ψ q = w₀ ∧ Ψ₁ (Sum.inr 0) q = w₁ :=
  begins_const (Sum.inr 0) one_pos (fun i j => near_const _ q₀ 1) (fun _ => near_const (0 : ℝ) q₀ 1) (fun _ => near_const (0 : ℝ) q₀ 1) (near_const (0 : ℝ) q₀ 1) (near_const (0 : ℝ) q₀ 1) (near_pot q₀ zero_le_one) (near_const _ q₀ 1) (by simp [metric])

/-- **The equation for both places together has a state that is not zero, near every point, in a region that does not depend on `K`.** -/
theorem not_zero [CompleteSpace W] [Nontrivial W] (E : Fin 2 → W →L[ℂ] W) (q₀ : Var → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∃ (Ψ : (Var → ℝ) → W) (Ψ₁ : Var → (Var → ℝ) → W) (Ψ₂ : Var → Var → (Var → ℝ) → W), Solves (Metric.ball q₀ R) K metric 0 0 0 0 pot (clock E) Ψ Ψ₁ Ψ₂ ∧ Ψ q₀ ≠ 0 := by
  obtain ⟨R, hR, H⟩ := states E q₀
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  refine ⟨R, hR, fun K hK => ?_⟩
  obtain ⟨Ψ, Ψ₁, Ψ₂, s, dat⟩ := H K hK w 0
  exact ⟨Ψ, Ψ₁, Ψ₂, s, by rw [(dat q₀ (Metric.mem_ball_self hR) rfl).1]; exact hw⟩

/-- **The equation for both places together has a state for every start that is a vector times a wave**, near every point, in a region that does not depend on `K` or on the wave. -/
theorem waves [CompleteSpace W] (E : Fin 2 → W →L[ℂ] W) (q₀ : Var → ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ K : ℝ, 0 < K → ∀ (k₀ k₁ : Var → ℝ) (w₀ w₁ : W),
      ∃ (Ψ : (Var → ℝ) → W) (Ψ₁ : Var → (Var → ℝ) → W) (Ψ₂ : Var → Var → (Var → ℝ) → W), Solves (Metric.ball q₀ R) K metric 0 0 0 0 pot (clock E) Ψ Ψ₁ Ψ₂ ∧
        ∀ q ∈ Metric.ball q₀ R, q (Sum.inr 0) = q₀ (Sum.inr 0) → Ψ q = Complex.exp (∑ j, Complex.I * K * k₀ j * ((q j - q₀ j : ℝ) : ℂ)) • w₀ ∧ Ψ₁ (Sum.inr 0) q = Complex.exp (∑ j, Complex.I * K * k₁ j * ((q j - q₀ j : ℝ) : ℂ)) • w₁ :=
  begins_wave (Sum.inr 0) one_pos (fun i j => near_const _ q₀ 1) (fun _ => near_const (0 : ℝ) q₀ 1) (fun _ => near_const (0 : ℝ) q₀ 1) (near_const (0 : ℝ) q₀ 1) (near_const (0 : ℝ) q₀ 1) (near_pot q₀ zero_le_one) (near_const _ q₀ 1) (by simp [metric])

/-- **The equation of `Solves` with these coefficients is the equation of the model**: `K⁻² ∑_x (∂²Ψ/∂f_x² - ∂²Ψ/∂a_x²) = ∑_x exp (4 a_x) (f_0 - f_1)² Ψ + 2 K⁻¹ ∑_x E_x Ψ`. -/
theorem plain {U : Set (Var → ℝ)} {K : ℝ} {E : Fin 2 → W →L[ℂ] W} {Ψ : (Var → ℝ) → W} {Ψ₁ : Var → (Var → ℝ) → W} {Ψ₂ : Var → Var → (Var → ℝ) → W}
    (s : Solves U K metric 0 0 0 0 pot (clock E) Ψ Ψ₁ Ψ₂) {q : Var → ℝ} (hq : q ∈ U) :
    (K : ℂ)⁻¹ ^ 2 • ∑ x : Fin 2, (Ψ₂ (Sum.inr x) (Sum.inr x) q - Ψ₂ (Sum.inl x) (Sum.inl x) q) = (pot q : ℂ) • Ψ q + (2 * (K : ℂ)⁻¹) • ∑ x : Fin 2, E x (Ψ q) := by
  have e := s.equation q hq
  have m : ∑ i : Var, ∑ j : Var, (metric q i j : ℂ) • Ψ₂ i j q = ∑ x : Fin 2, (Ψ₂ (Sum.inr x) (Sum.inr x) q - Ψ₂ (Sum.inl x) (Sum.inl x) q) := by
    simp [metric, Fintype.sum_sum_type, Fin.sum_univ_two, sub_eq_add_neg]
    abel
  rw [m] at e
  simpa [clock] using e

#print axioms near_pot
#print axioms states
#print axioms not_zero
#print axioms waves
#print axioms plain
end Twoplaces

#print axioms Twoplaces.near_pot
#print axioms Twoplaces.states
#print axioms Twoplaces.not_zero
#print axioms Twoplaces.waves
#print axioms Twoplaces.plain
