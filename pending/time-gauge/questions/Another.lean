import Built

/- What does it mean to ask the same question about the rest at different times? The questions of the clock decide this too. And a second clock divides the rest once more. -/
namespace Another
open Overlap Division Built

variable {F R T J S : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S] {D : Dial F R J S}

/-- **The same question at every time.** An operator of the universe that commutes with all questions of the clock acts on the rest alone, and in the same way at all readings. So "the same question at another
    time" has a meaning that nobody has to put in. Here `a` is the question about the rest. -/
theorem same_question [Nonempty R] (all : ∀ r r', D.Linked r r') {A : J →ₗ[F] J} (h : ∀ r Ψ, A (D.reads r Ψ) = D.reads r (A Ψ)) : ∃! a : S →ₗ[F] S, ∀ r Ψ, D.get r (A Ψ) = a (D.get r Ψ) := by
  obtain ⟨a, -, k⟩ := one_frame (W := A) h all
  refine ⟨a, k, fun b hb => LinearMap.ext fun u => ?_⟩
  obtain ⟨r⟩ := ‹Nonempty R›
  have e : D.get r (D.put r ((D.ov r r)⁻¹ • u)) = u := by rw [D.meet, smul_smul, mul_inv_cancel₀ (D.real r), one_smul]
  rw [← e, ← hb, k]

/-- **A second clock.** Let the questions `E` of a second clock commute with those of the first, let their loops give back numbers, let them be linked, and let none of them be excluded by the first clock. Then
    the rest is itself divided into the second clock and what is left, and at every reading of the first clock the second clock asks the same question. -/
theorem second [Nonempty R] (all : ∀ r r', D.Linked r r') {E : T → J →ₗ[F] J} (com : ∀ t r Ψ, E t (D.reads r Ψ) = D.reads r (E t Ψ)) (twice : ∀ t, E t ∘ₗ E t = E t) (loops : Loops E)
    (some : ∀ t, ∃ r Ψ, E t (D.reads r Ψ) ≠ 0) (t₀ : T) (l : ∀ t, Relation.ReflTransGen (fun t t' => ∃ r Ψ, E t (E t' (E t (D.reads r Ψ))) ≠ 0) t₀ t) :
    ∃ (S' : Submodule F S) (D' : Dial F T S S'), ∀ t r Ψ, D.get r (E t Ψ) = D'.reads t (D.get r Ψ) := by
  choose e he using fun t => (same_question all (com t)).exists
  have onto : ∀ r u, ∃ Ψ, D.get r Ψ = u := fun r u => ⟨D.put r ((D.ov r r)⁻¹ • u), by rw [D.meet, smul_smul, mul_inv_cancel₀ (D.real r), one_smul]⟩
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have row : ∀ X, Row e X → ∃ Y, Row E Y ∧ ∀ r Ψ, D.get r (Y Ψ) = X (D.get r Ψ) := fun X x => by
    induction x with
    | none => exact ⟨_, .none, fun r Ψ => rfl⟩
    | next t _ ih => obtain ⟨Y, y, k⟩ := ih; exact ⟨_, .next t y, fun r Ψ => by rw [LinearMap.comp_apply, LinearMap.comp_apply, he, k]⟩
  have tw : ∀ t, e t ∘ₗ e t = e t := fun t => LinearMap.ext fun u => by
    obtain ⟨Ψ, rfl⟩ := onto r₀ u
    rw [LinearMap.comp_apply, ← he, ← he]; exact congrArg _ (LinearMap.congr_fun (twice t) Ψ)
  have lp : Loops e := fun t X x => by
    obtain ⟨Y, y, k⟩ := row X x
    obtain ⟨z, hz⟩ := loops t Y y
    refine ⟨z, LinearMap.ext fun u => ?_⟩
    obtain ⟨Ψ, rfl⟩ := onto r₀ u
    have := congrArg (D.get r₀) (LinearMap.congr_fun hz Ψ)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, he, k] at this ⊢
    exact this
  -- What is not zero in the universe is not zero in the rest.
  have ne : ∀ (Y : J →ₗ[F] J) (X : S →ₗ[F] S), (∀ r Ψ, Y (D.reads r Ψ) = D.reads r (Y Ψ)) → (∀ r Ψ, D.get r (Y Ψ) = X (D.get r Ψ)) → (∃ r Ψ, Y (D.reads r Ψ) ≠ 0) → X ≠ 0 := fun Y X c k h e0 => by
    obtain ⟨r, Ψ, h⟩ := h
    apply h
    rw [c, Dial.reads, LinearMap.comp_apply, k, e0, LinearMap.zero_apply, map_zero]
  have so : ∀ t, e t ≠ 0 := fun t => ne _ _ (com t) (he t) (some t)
  have ln : ∀ t, Relation.ReflTransGen (Meet e) t₀ t := fun t => Relation.ReflTransGen.mono (fun t t' h => ne (E t ∘ₗ E t' ∘ₗ E t) (e t ∘ₗ e t' ∘ₗ e t) (fun r Ψ => by simp only [LinearMap.comp_apply, com])
    (fun r Ψ => by simp only [LinearMap.comp_apply, he]) h) (l t)
  obtain ⟨D', h'⟩ := built lp tw so t₀ ln
  exact ⟨_, D', fun t r Ψ => by rw [he, h']⟩

#print axioms same_question
#print axioms second
end Another
