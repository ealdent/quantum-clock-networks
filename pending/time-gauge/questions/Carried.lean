import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/- Yes/no questions `E t` that change smoothly with `t`. No condition is put on what one learns by asking one after the other: the clock may act on the rest in any way. Is there still a rule that says
   which state of the rest at the reading `t` is the same as a given state at the reading `0`? The questions themselves supply one: from each reading to the next, change as little as the questions allow. -/
namespace Carried
open scoped InnerProductSpace

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Yes/no questions about the universe. -/
structure Asks (E : ℝ → J →ₗ[ℂ] J) : Prop where
  twice : ∀ t x, E t (E t x) = E t x
  both : ∀ t x y, ⟪E t x, y⟫_ℂ = ⟪x, E t y⟫_ℂ

/-- A curve of states that is carried along by the questions. Each state `φ t` has the reading `t`, and nothing of its change `φ' t` has the reading `t`: it changes only as much as the question does. -/
structure Along (E : ℝ → J →ₗ[ℂ] J) (φ φ' : ℝ → J) : Prop where
  on : ∀ t, E t (φ t) = φ t
  rate : ∀ t, HasDerivAt φ (φ' t) t
  none : ∀ t, E t (φ' t) = 0

variable {E : ℝ → J →ₗ[ℂ] J} {φ φ' χ χ' : ℝ → J}

/-- **The comparison keeps all products of states.** -/
theorem kept (q : Asks E) (a : Along E φ φ') (b : Along E χ χ') (s t : ℝ) : ⟪φ s, χ s⟫_ℂ = ⟪φ t, χ t⟫_ℂ := by
  have d : ∀ t, HasDerivAt (fun t => ⟪φ t, χ t⟫_ℂ) 0 t := fun t => by
    have := (a.rate t).inner ℂ (b.rate t)
    have e₁ : ⟪φ t, χ' t⟫_ℂ = 0 := by rw [← a.on t, q.both, b.none, inner_zero_right]
    have e₂ : ⟪φ' t, χ t⟫_ℂ = 0 := by rw [← b.on t, ← q.both, a.none, inner_zero_left]
    rwa [e₁, e₂, add_zero] at this
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t

/-- A change of description that keeps the questions takes carried curves to carried curves. -/
theorem moved (a : Along E φ φ') {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) : Along E (fun t => W (φ t)) (fun t => W (φ' t)) where
  on t := by rw [← keep, a.on]
  rate t := (W.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (a.rate t)
  none t := by rw [← keep, a.none, map_zero]

/-- The rule that compares the rest at different readings. `P t u` is the state `u` of the rest at the reading `t`. For enough states `u` this is a carried curve. -/
structure Rule (E : ℝ → J →ₗ[ℂ] J) (D : Set S) (P : ℝ → S →ₗᵢ[ℂ] J) : Prop where
  dense : Dense D
  on : ∀ t u, E t (P t u) = P t u
  onto : ∀ t x, E t x = x → ∃ u, P t u = x
  rate : ∀ u ∈ D, ∃ φ', Along E (fun t => P t u) φ'

variable {D : Set S} {P Q : ℝ → S →ₗᵢ[ℂ] J}

theorem seen (d : Dense D) {u v : S} (h : ∀ x ∈ D, ⟪x, v⟫_ℂ = ⟪x, u⟫_ℂ) : v = u := by
  have : (fun x => ⟪x, v⟫_ℂ) = fun x => ⟪x, u⟫_ℂ := Continuous.ext_on d (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) h
  exact ext_inner_left ℂ fun x => congrFun this x

/-- **There is only one rule.** Every carried curve is one state of the rest at all readings. -/
theorem Rule.meets (q : Asks E) (r : Rule E D P) (a : Along E φ φ') {s : ℝ} {u : S} (h : φ s = P s u) (t : ℝ) : φ t = P t u := by
  obtain ⟨v, hv⟩ := r.onto t (φ t) (a.on t)
  rw [← hv]
  congr 1
  refine seen r.dense fun x hx => ?_
  obtain ⟨_, b⟩ := r.rate x hx
  have := kept q b a t s
  simp only [] at this
  rwa [← hv, h, (P t).inner_map_map, (P s).inner_map_map] at this

/-- Two such rules that agree at one reading agree at all readings. -/
theorem Rule.only (q : Asks E) (r : Rule E D P) (r' : Rule E D Q) {s : ℝ} (h : ∀ u, Q s u = P s u) (t : ℝ) (u : S) : Q t u = P t u := by
  have : (fun u => Q t u) = fun u => P t u := Continuous.ext_on r.dense (Q t).continuous (P t).continuous fun u hu => by
    obtain ⟨_, a⟩ := r'.rate u hu
    exact r.meets q a (h u) t
  exact congrFun this u

/-- **Any clock whose questions change smoothly fixes the history.** A change of description that keeps the questions does one thing `U` to the rest at all readings. Nothing is asked about how the clock and the
    rest act on each other. -/
theorem Rule.one_map (q : Asks E) (r : Rule E D P) {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) : ∃ U : S →ₗ[ℂ] S, ∀ t u, W (P t u) = P t (U u) := by
  have h : ∀ u, ∃ v, P 0 v = W (P 0 u) := fun u => r.onto 0 _ (by rw [← keep, r.on])
  choose f hf using h
  let U : S →ₗ[ℂ] S :=
    { toFun := f
      map_add' := fun u v => (P 0).injective (by simp only [map_add, hf])
      map_smul' := fun c u => (P 0).injective (by simp only [map_smul, hf, RingHom.id_apply]) }
  have hU : ∀ u, P 0 (U u) = W (P 0 u) := hf
  refine ⟨U, fun t u => ?_⟩
  -- `P t ∘ U` is continuous because `P 0 ∘ U = W ∘ P 0` is.
  have cont : ∀ t, Continuous fun u => P t (U u) := fun t => (P t).continuous.comp ((P 0).isometry.isUniformInducing.isInducing.continuous_iff.mpr (by
    have : ⇑(P 0) ∘ ⇑U = ⇑W ∘ ⇑(P 0) := funext hU
    rw [this]; exact W.continuous.comp (P 0).continuous))
  have : (fun u => W (P t u)) = fun u => P t (U u) := Continuous.ext_on r.dense (W.continuous.comp (P t).continuous) (cont t) fun u hu => by
    obtain ⟨_, a⟩ := r.rate u hu
    exact r.meets q (moved a keep) (hU u).symm t
  exact congrFun this u

/-- So what happens to the rest is a fact: if the history of the state `Ψ` of the universe is `ψ`, then after the change of description it is `U ∘ ψ`, with one `U`. -/
theorem Rule.history (q : Asks E) (r : Rule E D P) {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) : ∃ U : S →ₗ[ℂ] S, ∀ (Ψ : J) (ψ : ℝ → S), (∀ t, E t Ψ = P t (ψ t)) → ∀ t, E t (W Ψ) = P t (U (ψ t)) := by
  obtain ⟨U, hU⟩ := r.one_map q keep
  exact ⟨U, fun Ψ ψ h t => by rw [← keep, h, hU]⟩

#print axioms kept
#print axioms moved
#print axioms Rule.meets
#print axioms Rule.only
#print axioms Rule.one_map
#print axioms Rule.history
end Carried
