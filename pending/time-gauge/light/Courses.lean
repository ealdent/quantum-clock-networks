import Inlight
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/- **Matter along the course of the light.** Each point `z` of the space `Ω` is a possible classical state of the light, and `τ t z` is the state that the light has reached after the time `t`. The function `x` gives for each state of the light the state of the matter that belongs to it. It does not depend on a time. If one follows the light, `x` changes, and `Course` says that it obeys Schrödinger's equation with the force `F` of the classical light, up to a rest `r`. This is all that the theorems on the change of matter need. All that is found at a time `t` shows together exactly what the whole state shows (`Course.shows`). -/
namespace Courses
open MeasureTheory OneTime Inlight ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The state of the matter that belongs to the light at the time `t`, on the course that begins at `z`. `E` is the energy of the whole. -/
noncomputable def along (τ : ℝ → Ω → Ω) (x : Ω → W) (E : ℝ) (z : Ω) (t : ℝ) : W := turn (-E * t) • x (τ t z)

/-- **The matter follows the light.** `R` is the law of the matter by itself. -/
structure Course (μ : Measure Ω) (τ : ℝ → Ω → Ω) (R : ℝ → W ≃ₗᵢ[ℂ] W) (F : Ω → W →L[ℂ] W) (x r : Ω → W) (E g : ℝ) : Prop where
  /-- The light moves on by a law that keeps the weight. -/
  keeps : ∀ t, MeasurePreserving (τ t) μ μ
  start : ∀ z, τ 0 z = z
  goes : ∀ s t z, τ (s + t) z = τ s (τ t z)
  sym : ∀ z, adjoint (F z) = F z
  inside : MemLp x 2 μ
  whole : ∫ z, ‖x z‖ ^ 2 ∂μ = 1
  small : MemLp r 2 μ
  rest : ∫ z, ‖r z‖ ^ 2 ∂μ ≤ g ^ 2
  /-- Schrödinger's equation with the force of the light, seen from the law `R`. -/
  moves : ∀ z t, HasDerivAt (fun t => (R t).symm (along τ x E z t)) (-Complex.I • (R t).symm (F (τ t z) (along τ x E z t) + turn (-E * t) • r (τ t z))) t

/-- **All states together show at every time what the whole state shows.** The mean of every observation of the matter, over all courses of the light, does not depend on how long the light has been followed. -/
theorem Course.shows {μ : Measure Ω} {τ : ℝ → Ω → Ω} {R : ℝ → W ≃ₗᵢ[ℂ] W} {F : Ω → W →L[ℂ] W} {x r : Ω → W} {E g : ℝ} (h : Course μ τ R F x r E g) (B : W →L[ℂ] W) (t : ℝ) : ∫ z, ⟪along τ x E z t, B (along τ x E z t)⟫_ℂ ∂μ = ∫ z, ⟪x z, B (x z)⟫_ℂ ∂μ := by
  have m : AEStronglyMeasurable (fun z => ⟪x z, B (x z)⟫_ℂ) μ := h.inside.1.inner (B.continuous.comp_aestronglyMeasurable h.inside.1)
  have k := integral_map (h.keeps t).measurable.aemeasurable (f := fun z => ⟪x z, B (x z)⟫_ℂ) (by rw [(h.keeps t).map_eq]; exact m)
  rw [(h.keeps t).map_eq] at k
  rw [k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have u : turn (-E * t) * conj (turn (-E * t)) = 1 := by rw [Complex.mul_conj', turn_norm]; simp
  simp only [along, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, u, one_mul]

#print axioms Course.shows
end Courses
