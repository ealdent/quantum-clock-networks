import Lawful

/- How much freedom of description is left? One map `U` of the rest. If asking one question between two others gives back a number, `U` may be any change of basis. If the clock and the rest act on each other, asking
   does something to the rest, and `U` has to respect this. -/
namespace Bound
open Carried Lawful
open scoped InnerProductSpace

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {D : Set S} {P : ℝ → S →ₗᵢ[ℂ] J}

/-- What is done to the rest at the reading `0` by asking other questions and then the question `0` again: any operator made of the questions, seen from the reading `0`. -/
def Seen (E : ℝ → J →ₗ[ℂ] J) (P : ℝ → S →ₗᵢ[ℂ] J) (a : S → S) : Prop := ∃ l : List ℝ, ∀ u, P 0 (a u) = E 0 (l.foldr (fun t x => E t x) (P 0 u))

/-- **Interaction leaves less freedom, not more.** The one map `U` that a change of description may do to the rest commutes with everything the questions do to the rest. -/
theorem tied (q : Asks E) (r : Rule E D P) {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) : ∃ U : S →ₗ[ℂ] S, (∀ t u, W (P t u) = P t (U u)) ∧ ∀ a, Seen E P a → ∀ u, U (a u) = a (U u) := by
  obtain ⟨U, hU⟩ := r.one_map q keep
  refine ⟨U, hU, fun a ⟨l, ha⟩ u => (P 0).injective ?_⟩
  have pass : ∀ l : List ℝ, ∀ x, W (l.foldr (fun t x => E t x) x) = l.foldr (fun t x => E t x) (W x) := fun l => by
    induction l with
    | nil => intro x; rfl
    | cons t l ih => intro x; simp only [List.foldr_cons]; rw [keep, ih]
  rw [← hU, ha, keep, pass, hU, ha]

/-- **Then nothing is left free.** If only numbers commute with what the questions do to the rest, a change of description that keeps the questions is a number on the whole history: not even the basis of the rest
    can be chosen. -/
theorem nothing_free (q : Asks E) (r : Rule E D P) (whole : ∀ U : S →ₗ[ℂ] S, (∀ a, Seen E P a → ∀ u, U (a u) = a (U u)) → ∃ z : ℂ, ∀ u, U u = z • u) {W : J →L[ℂ] J} (keep : ∀ t x, W (E t x) = E t (W x)) :
    ∃ z : ℂ, (∀ t u, W (P t u) = z • P t u) ∧ ∀ Ψ t, E t (W Ψ) = z • E t Ψ := by
  obtain ⟨U, hU, c⟩ := tied q r keep
  obtain ⟨z, hz⟩ := whole U c
  refine ⟨z, fun t u => by rw [hU, hz, map_smul], fun Ψ t => ?_⟩
  obtain ⟨u, hu⟩ := r.onto t (E t Ψ) (q.twice t Ψ)
  rw [← keep, ← hu, hU, hz, map_smul]

/-- **The questions of such a clock know the law.** Let two symmetries of the universe move the questions in the same way. If only numbers commute with what the questions do to the rest, the two symmetries are the
    same on all that the clock shows, up to a number. So the law of the rest does not have to be given. It follows from the questions. -/
theorem law_fixed (q : Asks E) (r : Rule E D P) (whole : ∀ U : S →ₗ[ℂ] S, (∀ a, Seen E P a → ∀ u, U (a u) = a (U u)) → ∃ z : ℂ, ∀ u, U u = z • u) {V V' : ℝ → J →ₗᵢ[ℂ] J} (m : Moves E V) (m' : Moves E V') :
    ∃ z : ℝ → ℂ, (∀ t, ‖z t‖ = 1 ∨ ∀ u : S, u = 0) ∧ ∀ t s u, V' t (P s u) = z t • V t (P s u) := by
  have h : ∀ t, ∃ z : ℂ, ∀ s u, V (-t) (V' t (P s u)) = z • P s u := fun t => by
    obtain ⟨z, hz, _⟩ := nothing_free q r whole (W := ((V (-t)).comp (V' t)).toContinuousLinearMap) fun s x => by
      have a := m'.shift t s x
      have b := m.shift (-t) (s + t) (V' t x)
      rw [add_neg_cancel_right] at b
      simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_comp, Function.comp_apply]
      rw [a, b]
    exact ⟨z, hz⟩
  choose z hz using h
  refine ⟨z, fun t => ?_, fun t s u => ?_⟩
  · by_cases o : ∀ u : S, u = 0
    · exact Or.inr o
    · push_neg at o
      obtain ⟨u, hu⟩ := o
      have := congrArg norm (hz t 0 u)
      rw [(V (-t)).norm_map, (V' t).norm_map, (P 0).norm_map, norm_smul, (P 0).norm_map] at this
      exact Or.inl (mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) (by rw [one_mul]; exact this.symm))
  · rw [← map_smul, ← hz, ← m.add, add_neg_cancel, m.none]

#print axioms tied
#print axioms nothing_free
#print axioms law_fixed
end Bound
