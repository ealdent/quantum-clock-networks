import Carried

/- Where does the change of the rest come from? The questions may be any smooth family, with or without a symmetry, and `Ψ` may be any state of the universe. -/
namespace Unsure
open Carried
open scoped InnerProductSpace

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {D : Set S} {P : ℝ → S →ₗᵢ[ℂ] J}

/-- **All change comes from the answer "no".** The state `ψ t` of the rest at the reading `t` changes at a rate that depends only on `Ψ - E t Ψ`, the part of the state of the universe in which the clock does not
    show `t`. -/
theorem driven (q : Asks E) (r : Rule E D P) {Ψ : J} {ψ : ℝ → S} (h : ∀ t, E t Ψ = P t (ψ t)) {u : S} (hu : u ∈ D) :
    ∃ φ', Along E (fun t => P t u) φ' ∧ ∀ t, HasDerivAt (fun t => ⟪u, ψ t⟫_ℂ) ⟪φ' t, Ψ - E t Ψ⟫_ℂ t := by
  obtain ⟨φ', a⟩ := r.rate u hu
  refine ⟨φ', a, fun t => ?_⟩
  have e : (fun t => ⟪u, ψ t⟫_ℂ) = fun t => ⟪P t u, Ψ⟫_ℂ := funext fun t => by rw [← (P t).inner_map_map, ← h, ← q.both, r.on]
  have d := (a.rate t).inner ℂ (hasDerivAt_const t Ψ)
  rw [inner_zero_right, zero_add] at d
  rw [e, inner_sub_right, ← q.both, a.none, inner_zero_left, sub_zero]
  exact d

/-- **No change without doubt about the time.** If the clock shows `t` for certain, the rest is not changing at `t`. -/
theorem sure (q : Asks E) (r : Rule E D P) {Ψ : J} {ψ : ℝ → S} (h : ∀ t, E t Ψ = P t (ψ t)) {t : ℝ} (s : E t Ψ = Ψ) {u : S} (hu : u ∈ D) : HasDerivAt (fun t => ⟪u, ψ t⟫_ℂ) 0 t := by
  obtain ⟨φ', _, d⟩ := driven q r h hu
  have := d t
  rwa [s, sub_self, inner_zero_right] at this

/-- **How fast can the rest change?** At most as fast as the question changes, times the size of the part of the universe in which the clock does not show `t`. -/
theorem speed (q : Asks E) (r : Rule E D P) {Ψ : J} {ψ : ℝ → S} (h : ∀ t, E t Ψ = P t (ψ t)) {u : S} (hu : u ∈ D) {k : ℝ} {t : ℝ} (hk : ∀ φ', HasDerivAt (fun t => P t u) φ' t → ‖φ'‖ ≤ k) :
    ∃ v : ℂ, HasDerivAt (fun t => ⟪u, ψ t⟫_ℂ) v t ∧ ‖v‖ ≤ k * ‖Ψ - E t Ψ‖ := by
  obtain ⟨φ', a, d⟩ := driven q r h hu
  exact ⟨_, d t, (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hk _ (a.rate t)) (norm_nonneg _))⟩

/-- **Sharp questions have no rule.** If a "yes" at one reading excludes a "yes" at every other reading, then no state at all is carried along, and the questions do not say which states at different readings are
    the same. This is the ideal clock, for which the history is known to be ambiguous. -/
theorem sharp (q : Asks E) (ex : ∀ s t, s ≠ t → ∀ x, E s (E t x) = 0) {φ φ' : ℝ → J} (a : Along E φ φ') (t : ℝ) : φ t = 0 := by
  have o : ∀ s, s ≠ t → ⟪φ s, φ t⟫_ℂ = 0 := fun s hs => by
    rw [← a.on s, q.both, ← a.on t, ex s t hs, inner_zero_right]
  have c : Filter.Tendsto (fun s => ⟪φ s, φ t⟫_ℂ) (nhdsWithin t {t}ᶜ) (nhds ⟪φ t, φ t⟫_ℂ) := ((a.rate t).continuousAt.inner continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have z : Filter.Tendsto (fun s => ⟪φ s, φ t⟫_ℂ) (nhdsWithin t {t}ᶜ) (nhds 0) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (o s hs).symm)
  exact inner_self_eq_zero.mp (tendsto_nhds_unique c z)

#print axioms driven
#print axioms sure
#print axioms speed
#print axioms sharp
end Unsure
