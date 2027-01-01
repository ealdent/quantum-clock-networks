import York
import Positive

/- General relativity with a positive cosmological constant. The waves act on each other in every way that Einstein's equations contain. -/
namespace Einstein
open Set Filter Topology Sinks Beside Upheld Paired Positive York MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z : Type*} [TopologicalSpace Z] {M : Type*} [MeasurableSpace M]

/-- The assumption of `thins_closed`: space has no long necks. -/
def Wide (μ : Measure M) (L : (M → ℝ) → M → ℝ) (φ u : M → ℝ) (t V : ℝ) : Prop :=
  ∫ x, L φ x / φ x * u x ^ 2 ∂μ + 4 * -t * (∫ x, φ x ^ 4 * u x ^ 2 ∂μ - 1 / 36 / V) ≤ ∫ x, u x * L u x ∂μ

/-- A family of universes. A point `z` of `Z` says which waves and which matter there are. For each volume `v` the constraint of general relativity has a solution, and `t v z` is the square of the expansion rate without the part of empty space.
    `m` is the largest share that the energy can be below zero at the start. -/
structure Family (a Λ m : ℝ) (μ : Z → Measure M) (L : Z → (M → ℝ) → M → ℝ) (φ u g g' : ℝ → Z → M → ℝ) (t r : ℝ → Z →ᵇ ℝ) : Prop where
  a0 : 0 < a
  Λ0 : 0 < Λ
  m0 : 0 ≤ m
  half : m ≤ 1 / 2
  slice : ∀ v, a ≤ v → ∀ z, Slice (μ z) (L z) (φ v z) (u v z) (g v z) (g' v z) (t v z) (r v z) v
  low : ∀ v, a ≤ v → ∀ z, -(m * (a / v) ^ (2 / 3 : ℝ)) ≤ 1 / (2 * Λ) * t v z
  wide : ∀ v, a ≤ v → ∀ z, t v z < 0 → Wide (μ z) (L z) (φ v z) (u v z) (t v z) v
  der : ∀ v, a ≤ v → HasDerivAt t (r v) v

variable {a Λ m : ℝ} {μ : Z → Measure M} {L : Z → (M → ℝ) → M → ℝ} {φ u g g' : ℝ → Z → M → ℝ} {t r : ℝ → Z →ᵇ ℝ}

/-- On a space without metrics of positive scalar curvature, such as a torus, two of the assumptions hold by themselves, with `m = 0`. -/
theorem torus [Nonempty M] (a0 : 0 < a) (Λ0 : 0 < Λ) (slice : ∀ v, a ≤ v → ∀ z, Slice (μ z) (L z) (φ v z) (u v z) (g v z) (g' v z) (t v z) (r v z) v) (matter : ∀ v, a ≤ v → ∀ z x, 0 ≤ g v z x)
    (none : ∀ z, ∀ φ : M → ℝ, (∀ x, 0 < φ x) → (∀ x, 0 ≤ L z φ x) → ∀ x, L z φ x = 0) (der : ∀ v, a ≤ v → HasDerivAt t (r v) v) : Family a Λ 0 μ L φ u g g' t r := by
  have t0 : ∀ v, a ≤ v → ∀ z, 0 ≤ t v z := fun v hv z => (never_negative (slice v hv z).pos (slice v hv z).eq (matter v hv z) (none z)).1
  exact ⟨a0, Λ0, le_rfl, by norm_num, slice, fun v hv z => by have := t0 v hv z; rw [zero_mul, neg_zero]; positivity, fun v hv z n => absurd n (t0 v hv z).not_gt, der⟩

/-- The energy of all waves and all matter, as a share of the energy of empty space, as an operator. -/
noncomputable def energy (Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)) (Λ : ℝ) (t : ℝ → Z →ᵇ ℝ) (v : ℝ) : E →L[ℂ] E := Q ((1 / (2 * Λ)) • t v)

/-- **General relativity has the property that the main theorem needs.** -/
theorem holds {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (hQ : Rule Q) (unit : ∀ x, (⟪x, Q 1 x⟫_ℂ).re ≤ ‖x‖ ^ 2) (h : Family a Λ m μ L φ u g g' t r) :
    Holds (energy Q Λ t) (energy Q Λ r) (2 / 3) (‖energy Q Λ t a‖ + 1) m a := by
  have c : 0 < 1 / (2 * Λ) := by have := h.Λ0; positivity
  refine carries_over hQ unit (k := fun v => (1 / (2 * Λ)) • t v) (k' := fun v => (1 / (2 * Λ)) • r v) h.a0 (by norm_num) h.m0 h.half (fun v hv => HasDerivAt.const_smul (1 / (2 * Λ)) (h.der v hv)) (fun v hv z => ?_) (fun v hv z => ?_)
  · simpa using h.low v hv z
  · have thin : r v z ≤ -(2 / 3 / v) * t v z := by
      rcases le_or_gt 0 (t v z) with p | n
      · exact thins (h.slice v hv z) p
      · exact thins_closed (h.slice v hv z) (h.wide v hv z n)
    have := mul_le_mul_of_nonneg_left thin c.le
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
    linarith

/-- **One time out of general relativity.** Take the constraint of general relativity for the volume, `x'' = -κ² (1 + energy) x`, in which nothing is a time, with any translation of energies into operators that keeps them from being negative.
    Its solutions and the pairs of histories that obey Schrödinger's equation in one time belong to each other one to one. The distance has the explicit bound `far`, which goes to zero. -/
theorem one_time [CompleteSpace E] {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (hQ : Rule Q) (unit : ∀ x, (⟪x, Q 1 x⟫_ℂ).re ≤ ‖x‖ ^ 2) (h : Family a Λ m μ L φ u g g' t r) (κ : ℝ) :
    let K := energy Q Λ t
    let d := far (2 / 3) (‖energy Q Λ t a‖ + 1) m a κ
    Tendsto d atTop (𝓝 0) ∧
    (∀ x f, Timeless K κ a x f → ∃ ψ χ, (Lives K κ a ψ ∧ Lives K (-κ) a χ) ∧ (∀ v, a ≤ v → ‖x v - ψ v‖ ≤ d v * max ‖x a‖ ‖f a‖ ∧ ‖f v - χ v‖ ≤ d v * max ‖x a‖ ‖f a‖) ∧
      ∀ ψ' χ', Lives K κ a ψ' → Lives K (-κ) a χ' → Tendsto (fun v => x v - ψ' v) atTop (𝓝 0) → Tendsto (fun v => f v - χ' v) atTop (𝓝 0) → ∀ v, a ≤ v → ψ' v = ψ v ∧ χ' v = χ v) ∧
    (∀ ψ χ, Lives K κ a ψ → Lives K (-κ) a χ → ∃ x f, Timeless K κ a x f ∧ (∀ v, a ≤ v → ‖x v - ψ v‖ ≤ d v * max ‖ψ a‖ ‖χ a‖ ∧ ‖f v - χ v‖ ≤ d v * max ‖ψ a‖ ‖χ a‖) ∧
      ∀ x' f', Timeless K κ a x' f' → Tendsto (fun v => x' v - ψ v) atTop (𝓝 0) → Tendsto (fun v => f' v - χ v) atTop (𝓝 0) → ∀ v, a ≤ v → x' v = x v ∧ f' v = f v) :=
  ⟨far_fades (holds hQ unit h), fun _ _ T => to_one_time (holds hQ unit h) T, fun _ _ l l' => from_one_time (holds hQ unit h) l l'⟩

end Einstein

#print axioms Einstein.torus
#print axioms Einstein.holds
#print axioms Einstein.one_time
