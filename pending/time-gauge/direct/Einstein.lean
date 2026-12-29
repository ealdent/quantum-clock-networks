import York
import Positive

/- General relativity with a positive cosmological constant on a space without metrics of positive scalar curvature, such as a torus. The waves act on each other in every way that Einstein's equations contain. -/
namespace Einstein
open Set Filter Topology Sinks Beside Upheld Paired Positive York MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z : Type*} [TopologicalSpace Z] {M : Type*} [MeasurableSpace M]

/-- A family of universes. A point `z` of `Z` says which waves and which matter there are. For each volume `v` the constraint of general relativity has a solution, and `t v z` is the square of the expansion rate without the part of empty space. -/
structure Family (a : ℝ) (μ : Z → Measure M) (L : Z → (M → ℝ) → M → ℝ) (φ u g g' : ℝ → Z → M → ℝ) (t r : ℝ → Z →ᵇ ℝ) : Prop where
  a0 : 0 < a
  slice : ∀ v, a ≤ v → ∀ z, Slice (μ z) (L z) (φ v z) (u v z) (g v z) (g' v z) (t v z) (r v z) v
  matter : ∀ v, a ≤ v → ∀ z x, 0 ≤ g v z x
  /-- No metric on this space has positive scalar curvature. -/
  none : ∀ z, ∀ φ : M → ℝ, (∀ x, 0 < φ x) → (∀ x, 0 ≤ L z φ x) → ∀ x, L z φ x = 0
  der : ∀ v, a ≤ v → HasDerivAt t (r v) v

variable {a Λ : ℝ} {μ : Z → Measure M} {L : Z → (M → ℝ) → M → ℝ} {φ u g g' : ℝ → Z → M → ℝ} {t r : ℝ → Z →ᵇ ℝ}

/-- The energy of all waves and all matter, as a share of the energy of empty space, as an operator. -/
noncomputable def energy (Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)) (Λ : ℝ) (t : ℝ → Z →ᵇ ℝ) (v : ℝ) : E →L[ℂ] E := Q ((1 / (2 * Λ)) • t v)

/-- **General relativity has the property that the main theorem needs.** -/
theorem holds [Nonempty M] {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (hQ : Rule Q) (Λ0 : 0 < Λ) (h : Family a μ L φ u g g' t r) :
    Holds (energy Q Λ t) (energy Q Λ r) (2 / 3) (‖energy Q Λ t a‖ + 1) a := by
  have c : 0 < 1 / (2 * Λ) := by positivity
  have t0 : ∀ v, a ≤ v → ∀ z, 0 ≤ t v z := fun v hv z => (never_negative (h.slice v hv z).pos (h.slice v hv z).eq (h.matter v hv z) (h.none z)).1
  refine carries_over hQ (k := fun v => (1 / (2 * Λ)) • t v) (k' := fun v => (1 / (2 * Λ)) • r v) h.a0 (by norm_num) (fun v hv => HasDerivAt.const_smul (1 / (2 * Λ)) (h.der v hv)) (fun v hv z => ?_) (fun v hv z => ?_)
  · simpa using mul_nonneg c.le (t0 v hv z)
  · have := mul_le_mul_of_nonneg_left (thins (h.slice v hv z) (t0 v hv z)) c.le
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
    linarith

/-- **One time out of general relativity.** Take the constraint of general relativity for the volume, `x'' = -κ² (1 + energy) x`, in which nothing is a time, with any translation of energies into operators that keeps them from being negative.
    Its solutions and the pairs of histories that obey Schrödinger's equation in one time belong to each other one to one. The distance has the explicit bound `far`, which goes to zero. -/
theorem one_time [Nonempty M] [CompleteSpace E] {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (hQ : Rule Q) (Λ0 : 0 < Λ) (h : Family a μ L φ u g g' t r) (κ : ℝ) :
    let K := energy Q Λ t
    let d := far (2 / 3) (‖energy Q Λ t a‖ + 1) a κ
    Tendsto d atTop (𝓝 0) ∧
    (∀ x f, Timeless K κ a x f → ∃ ψ χ, (Lives K κ a ψ ∧ Lives K (-κ) a χ) ∧ (∀ v, a ≤ v → ‖x v - ψ v‖ ≤ d v * max ‖x a‖ ‖f a‖ ∧ ‖f v - χ v‖ ≤ d v * max ‖x a‖ ‖f a‖) ∧
      ∀ ψ' χ', Lives K κ a ψ' → Lives K (-κ) a χ' → Tendsto (fun v => x v - ψ' v) atTop (𝓝 0) → Tendsto (fun v => f v - χ' v) atTop (𝓝 0) → ∀ v, a ≤ v → ψ' v = ψ v ∧ χ' v = χ v) ∧
    (∀ ψ χ, Lives K κ a ψ → Lives K (-κ) a χ → ∃ x f, Timeless K κ a x f ∧ (∀ v, a ≤ v → ‖x v - ψ v‖ ≤ d v * max ‖ψ a‖ ‖χ a‖ ∧ ‖f v - χ v‖ ≤ d v * max ‖ψ a‖ ‖χ a‖) ∧
      ∀ x' f', Timeless K κ a x' f' → Tendsto (fun v => x' v - ψ v) atTop (𝓝 0) → Tendsto (fun v => f' v - χ v) atTop (𝓝 0) → ∀ v, a ≤ v → x' v = x v ∧ f' v = f v) :=
  ⟨far_fades (holds hQ Λ0 h), fun _ _ T => to_one_time (holds hQ Λ0 h) T, fun _ _ l l' => from_one_time (holds hQ Λ0 h) l l'⟩

end Einstein

#print axioms Einstein.holds
#print axioms Einstein.one_time
