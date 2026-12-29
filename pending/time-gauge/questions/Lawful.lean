import Carried

/- Let the questions be moved by a symmetry of the universe: `V t` takes the question `E s` to `E (s + t)`. Nothing is asked about how the clock and the rest act on each other. Does the rest obey one law? -/
namespace Lawful
open Carried
open scoped InnerProductSpace

variable {J S X : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {D : Set S} {P : ℝ → S →ₗᵢ[ℂ] J}

/-- A symmetry of the universe that moves the questions. -/
structure Moves (E : ℝ → J →ₗ[ℂ] J) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  none : ∀ x, V 0 x = x
  add : ∀ s t x, V (s + t) x = V s (V t x)
  shift : ∀ t s x, V t (E s x) = E (s + t) (V t x)

variable {V : ℝ → J →ₗᵢ[ℂ] J}

/-- The symmetry takes carried curves to carried curves. -/
theorem carries (m : Moves E V) (t : ℝ) {φ φ' : ℝ → J} (a : Along E φ φ') : Along E (fun s => V t (φ (s - t))) (fun s => V t (φ' (s - t))) where
  on s := by
    have := m.shift t (s - t) (φ (s - t))
    rwa [sub_add_cancel, a.on, eq_comm] at this
  rate s := ((V t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((a.rate (s - t)).comp_sub_const s t)
  none s := by
    have := m.shift t (s - t) (φ' (s - t))
    rwa [sub_add_cancel, a.none, map_zero, eq_comm] at this

/-- **One law for ever, whatever the clock and the rest do to each other.** There is a group of maps `w t` of the rest, and in every state that the symmetry leaves unchanged the rest is in the state
    `w t u` at the reading `t` if it is in the state `u` at the reading `0`. -/
theorem law (q : Asks E) (r : Rule E D P) (m : Moves E V) : ∃ w : ℝ → S →ₗᵢ[ℂ] S, (∀ t u, V t (P 0 u) = P t (w t u)) ∧ (∀ u, w 0 u = u) ∧ (∀ s t u, w (s + t) u = w s (w t u)) ∧
    ∀ Ψ, (∀ t, V t Ψ = Ψ) → ∃ u, ∀ t, E t Ψ = P t (w t u) := by
  have h : ∀ t u, ∃ v, P t v = V t (P 0 u) := fun t u => r.onto t _ (by
    have := m.shift t 0 (P 0 u)
    rwa [zero_add, r.on, eq_comm] at this)
  choose f hf using h
  let w : ℝ → S →ₗᵢ[ℂ] S := fun t =>
    { toFun := f t
      map_add' := fun u v => (P t).injective (by simp only [map_add, hf])
      map_smul' := fun c u => (P t).injective (by simp only [map_smul, hf, RingHom.id_apply])
      norm_map' := fun u => by
        have := congrArg norm (hf t u)
        rwa [(P t).norm_map, (V t).norm_map, (P 0).norm_map] at this }
  have hw : ∀ t u, V t (P 0 u) = P t (w t u) := fun t u => (hf t u).symm
  -- The symmetry moves the rule at `s` to the rule at `s + t`, up to `w t`.
  have key : ∀ t s u, V t (P s u) = P (s + t) (w t u) := fun t s u => by
    have : (fun u => V t (P s u)) = fun u => P (s + t) (w t u) := Continuous.ext_on r.dense ((V t).continuous.comp (P s).continuous) ((P (s + t)).continuous.comp (w t).continuous) fun u hu => by
      obtain ⟨_, a⟩ := r.rate u hu
      have := r.meets q (carries m t a) (s := t) (u := w t u) (by simp only [sub_self]; exact hw t u) (s + t)
      simpa using this
    exact congrFun this u
  refine ⟨w, hw, fun u => (P 0).injective ?_, fun s t u => (P (s + t)).injective ?_, fun Ψ hΨ => ?_⟩
  · rw [← hw, m.none]
  · rw [← hw, m.add, hw t, key, add_comm t s]
  · obtain ⟨u, hu⟩ := r.onto 0 (E 0 Ψ) (q.twice 0 Ψ)
    refine ⟨u, fun t => ?_⟩
    have := m.shift t 0 Ψ
    rw [zero_add, hΨ] at this
    rw [← this, ← hu, hw]

/-- **Unchanged states need not have a length.** Let `Ψ` be anything that gives a value to each state of the universe and gives the same value after the symmetry. Then what it says about the rest at the reading
    `t` is what it says at the reading `0`, moved by the law. -/
theorem unmeasured {w : ℝ → S →ₗᵢ[ℂ] S} (hw : ∀ t u, V t (P 0 u) = P t (w t u)) {Ψ : J → X} (hΨ : ∀ t x, Ψ (V t x) = Ψ x) (t : ℝ) (u : S) : Ψ (P t (w t u)) = Ψ (P 0 u) := by
  rw [← hw, hΨ]

/-- The law is smooth if the symmetry is: `w t u` depends continuously on `t`. -/
theorem smooth (r : Rule E D P) (m : Moves E V) {w : ℝ → S →ₗᵢ[ℂ] S} (hw : ∀ t u, V t (P 0 u) = P t (w t u)) (cont : ∀ x, Continuous fun t => V t x) {u : S} (hu : u ∈ D) :
    Filter.Tendsto (fun t => w t u) (nhds 0) (nhds u) := by
  obtain ⟨φ', a⟩ := r.rate u hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ t, ‖w t u - u‖ = ‖V t (P 0 u) - P t u‖ := fun t => by rw [hw, ← map_sub, (P t).norm_map]
  simp only [e]
  have c : Filter.Tendsto (fun t => ‖V t (P 0 u) - P t u‖) (nhds 0) (nhds ‖V 0 (P 0 u) - P 0 u‖) := (((cont (P 0 u)).tendsto 0).sub (a.rate 0).continuousAt.tendsto).norm
  simpa [m.none] using c

/-- **The law is a fact.** After any change of description that keeps the questions the rest obeys the same law, written in another basis: the change `U` takes one history to the other at every reading. -/
theorem fact (q : Asks E) (r : Rule E D P) {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) {w : ℝ → S →ₗᵢ[ℂ] S} : ∃ U : S →ₗ[ℂ] S, ∀ (Ψ : J) (u : S), (∀ t, E t Ψ = P t (w t u)) → ∀ t, E t (W Ψ) = P t (U (w t u)) := by
  obtain ⟨U, hU⟩ := r.history q keep
  exact ⟨U, fun Ψ u h => hU Ψ _ h⟩

#print axioms carries
#print axioms law
#print axioms unmeasured
#print axioms smooth
#print axioms fact
end Lawful
