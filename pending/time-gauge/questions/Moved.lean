import Division

/- A change of the whole universe that moves the readings of the clock along. -/
namespace Moved
open Overlap Division

variable {F R J S : Type*} [Field F] [AddCommGroup J] [Module F J] [AddCommGroup S] [Module F S]

/-- The change `V` of the universe takes the question `r` to the question `φ r`. -/
def Moves (D : Dial F R J S) (V : J ≃ₗ[F] J) (φ : R → R) : Prop := ∀ r Ψ, V (D.reads r Ψ) = D.reads (φ r) (V Ψ)

/-- The division as it looks after the change. -/
def seen (D : Dial F R J S) (V : J ≃ₗ[F] J) (φ : R → R) : Dial F R J S where
  put r := V.symm.toLinearMap ∘ₗ D.put (φ r)
  get r := D.get (φ r) ∘ₗ V.toLinearMap
  ov r r' := D.ov (φ r) (φ r')
  meet r r' u := by simp [D.meet]
  real r := D.real (φ r)

variable {D : Dial F R J S} {V : J ≃ₗ[F] J} {φ : R → R}

theorem agrees (h : Moves D V φ) : Agree D (seen D V φ) := fun r Ψ => by
  have := congrArg V.symm (h r Ψ)
  simpa [Dial.reads, seen] using this

/-- **No interaction.** A change of the universe that moves linked readings along acts on the clock and on the rest separately. What it does to the rest is one map `w`, the same at every reading. -/
theorem separate (h : Moves D V φ) (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ (w : S ≃ₗ[F] S) (z : R → F), (∀ r, z r ≠ 0) ∧ ∀ r Ψ, D.get (φ r) (V Ψ) = z r • w (D.get r Ψ) :=
  one_division (agrees h) all

/-- **One law.** Let the state of the universe not change under `V`. Then the rest moves from the reading `r` to the reading `φ r` by the map `w`, whatever `r` is and whatever the state is.
    No energy operator, no division and no absence of interaction is assumed. -/
theorem law (h : Moves D V φ) (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ (w : S ≃ₗ[F] S) (z : R → F), (∀ r, z r ≠ 0) ∧ ∀ Ψ, V Ψ = Ψ → ∀ r, D.get (φ r) Ψ = z r • w (D.get r Ψ) := by
  obtain ⟨w, z, z0, e⟩ := separate h all
  exact ⟨w, z, z0, fun Ψ hΨ r => by rw [← e, hΨ]⟩

/-- After `n` such steps the rest has moved by the `n`-th power of `w`. -/
theorem steps (h : Moves D V φ) (all : ∀ r r', D.Linked r r') [Nonempty R] : ∃ w : S ≃ₗ[F] S, ∀ (n : ℕ) (r : R), ∃ z : F, z ≠ 0 ∧ ∀ Ψ, V Ψ = Ψ → D.get (φ^[n] r) Ψ = z • (w ^ n) (D.get r Ψ) := by
  obtain ⟨w, z, z0, e⟩ := law h all
  refine ⟨w, fun n => ?_⟩
  induction n with
  | zero => exact fun r => ⟨1, one_ne_zero, fun Ψ _ => by simp⟩
  | succ n ih =>
    intro r
    obtain ⟨x, x0, k⟩ := ih r
    refine ⟨z (φ^[n] r) * x, mul_ne_zero (z0 _) x0, fun Ψ hΨ => ?_⟩
    rw [Function.iterate_succ_apply', e Ψ hΨ, k Ψ hΨ, map_smul, smul_smul, pow_succ']; rfl

/-- **A group of changes gives a group of laws.** If the changes `V t` follow one another as `V (s + t) = V s V t`, so do the maps `w t` of the rest, up to numbers. -/
theorem group {T : Type*} [Add T] {V : T → J ≃ₗ[F] J} {φ : T → R → R} (h : ∀ t, Moves D (V t) (φ t)) (add : ∀ s t Ψ, V (s + t) Ψ = V s (V t Ψ)) (addφ : ∀ s t r, φ (s + t) r = φ s (φ t r))
    (onto : ∀ r u, ∃ Ψ, D.get r Ψ = u) (all : ∀ r r', D.Linked r r') [Nonempty R] :
    ∃ w : T → S ≃ₗ[F] S, (∀ t r, ∃ z : F, z ≠ 0 ∧ ∀ Ψ, D.get (φ t r) (V t Ψ) = z • w t (D.get r Ψ)) ∧ ∀ s t, ∃ z : F, z ≠ 0 ∧ ∀ u, w (s + t) u = z • w s (w t u) := by
  choose w z z0 e using fun t => separate (h t) all
  refine ⟨w, fun t r => ⟨z t r, z0 t r, e t r⟩, fun s t => ?_⟩
  obtain ⟨r⟩ := ‹Nonempty R›
  refine ⟨(z (s + t) r)⁻¹ * (z s (φ t r) * z t r), mul_ne_zero (inv_ne_zero (z0 _ _)) (mul_ne_zero (z0 _ _) (z0 _ _)), fun u => ?_⟩
  obtain ⟨Ψ, rfl⟩ := onto r u
  have a := e (s + t) r Ψ
  rw [add, addφ, e s, e t, map_smul, smul_smul] at a
  rw [mul_smul, a, smul_smul, inv_mul_cancel₀ (z0 _ _), one_smul]

#print axioms separate
#print axioms law
#print axioms steps
#print axioms group
end Moved
