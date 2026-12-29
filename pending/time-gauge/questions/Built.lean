import Division

/- Nothing is given but a space of states of the universe and a set of questions. When do the questions belong to a clock, and what is then the rest of the universe? -/
namespace Built
open Overlap Division

variable {F R J : Type*} [Field F] [AddCommGroup J] [Module F J]

/-- Questions asked one after the other. -/
inductive Row (E : R → J →ₗ[F] J) : (J →ₗ[F] J) → Prop
  | none : Row E LinearMap.id
  | next (r : R) {X : J →ₗ[F] J} : Row E X → Row E (E r ∘ₗ X)

/-- **A loop of questions gives back a number.** Ask `r`, then any other questions, then `r` again. The state after the last question is the state after the first one, up to a number. So nothing is
    learned about anything else than the clock. -/
def Loops (E : R → J →ₗ[F] J) : Prop := ∀ (r : R) (X : J →ₗ[F] J), Row E X → ∃ z : F, E r ∘ₗ X ∘ₗ E r = z • E r

/-- Two questions overlap if asking `r`, `r'`, `r` can give yes every time. -/
def Meet (E : R → J →ₗ[F] J) (r r' : R) : Prop := E r ∘ₗ E r' ∘ₗ E r ≠ 0

theorem Row.comp {E : R → J →ₗ[F] J} {X Y : J →ₗ[F] J} (x : Row E X) (y : Row E Y) : Row E (X ∘ₗ Y) := by
  induction x with
  | none => simpa using y
  | next r _ ih => rw [LinearMap.comp_assoc]; exact .next r ih

/-- The questions of a clock have this property. -/
theorem loops_of_dial {S : Type*} [AddCommGroup S] [Module F S] (D : Dial F R J S) : Loops D.reads := by
  have key : ∀ X, Row D.reads X → ∀ r, ∃ (r' : R) (z : F), ∀ u, X (D.put r u) = z • D.put r' u := by
    intro X x r
    induction x with
    | none => exact ⟨r, 1, fun u => by simp⟩
    | next s _ ih =>
      obtain ⟨r', z, h⟩ := ih
      exact ⟨s, z * D.ov s r', fun u => by simp [h, Dial.reads, D.meet, smul_smul]⟩
  intro r X x
  obtain ⟨r', z, h⟩ := key X x r
  exact ⟨z * D.ov r r', LinearMap.ext fun Ψ => by simp [Dial.reads, h, D.meet, smul_smul]⟩

variable {E : R → J →ₗ[F] J}

/-- A chain of overlapping questions can be walked there and back without losing the state. -/
theorem walk (loops : Loops E) (twice : ∀ r, E r ∘ₗ E r = E r) {r₀ r : R} (l : Relation.ReflTransGen (Meet E) r₀ r) :
    ∃ X Y : J →ₗ[F] J, Row E X ∧ Row E Y ∧ ∃ z : F, z ≠ 0 ∧ E r₀ ∘ₗ Y ∘ₗ E r ∘ₗ X ∘ₗ E r₀ = z • E r₀ ∧ ∃ y : F, y ≠ 0 ∧ E r ∘ₗ X ∘ₗ E r₀ ∘ₗ Y ∘ₗ E r = y • E r := by
  have T : ∀ r Ψ, E r (E r Ψ) = E r Ψ := fun r Ψ => LinearMap.congr_fun (twice r) Ψ
  induction l with
  | refl => exact ⟨_, _, .none, .none, 1, one_ne_zero, by ext Ψ; simp [T], 1, one_ne_zero, by ext Ψ; simp [T]⟩
  | @tail b c _ o ih =>
    obtain ⟨X, Y, x, y, z, z0, hz, y', y0, hy⟩ := ih
    obtain ⟨p, hp⟩ := loops b _ (.next c .none)
    simp only [LinearMap.comp_id] at hp
    have p0 : p ≠ 0 := fun e => o (by rw [hp, e, zero_smul])
    have P : ∀ Ψ, E b (E c (E b Ψ)) = p • E b Ψ := fun Ψ => LinearMap.congr_fun hp Ψ
    obtain ⟨q, hq⟩ := loops c _ (.next b .none)
    simp only [LinearMap.comp_id] at hq
    have Q : ∀ Ψ, E c (E b (E c Ψ)) = q • E c Ψ := fun Ψ => LinearMap.congr_fun hq Ψ
    have q0 : q ≠ 0 := by
      intro e
      apply o
      ext Ψ
      have a := P (E c (E b Ψ))
      have b' := congrArg (E b) (Q (E b Ψ))
      rw [e, zero_smul, map_zero] at b'
      have c' : p • E b (E c (E b Ψ)) = 0 := by rw [← a]; exact b'
      simpa using (smul_eq_zero.mp c').resolve_left p0
    refine ⟨E b ∘ₗ X, Y ∘ₗ E b, .next b x, y.comp (by simpa using Row.next b (E := E) .none), z * p, mul_ne_zero z0 p0, ?_, y' * q, mul_ne_zero y0 q0, ?_⟩
    · ext Ψ
      have := LinearMap.congr_fun hz Ψ
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this ⊢
      rw [P, map_smul, map_smul, this, smul_smul, mul_comm]
    · ext Ψ
      have := LinearMap.congr_fun hy (E c Ψ)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this ⊢
      rw [this, map_smul, Q, smul_smul]

/-- **The questions build the clock and the rest.** Let every loop of questions give back a number, and let the questions be linked by chains of overlaps. Then there is a division of the universe
    into a clock and a rest for which these questions are the readings of the clock. The rest is the set of states for which one of the questions is answered with yes. -/
theorem built (loops : Loops E) (twice : ∀ r, E r ∘ₗ E r = E r) (ne : ∀ r, E r ≠ 0) (r₀ : R) (l : ∀ r, Relation.ReflTransGen (Meet E) r₀ r) :
    ∃ D : Dial F R J (LinearMap.range (E r₀)), ∀ r, D.reads r = E r := by
  have T : ∀ r Ψ, E r (E r Ψ) = E r Ψ := fun r Ψ => LinearMap.congr_fun (twice r) Ψ
  choose X Y x y z z0 hz y' y0 hy using fun r => walk loops twice (l r)
  have fix : ∀ u : LinearMap.range (E r₀), E r₀ u = u := fun ⟨_, Ψ, e⟩ => by simp [← e, T]
  have num : ∀ r r', ∃ c : F, ∀ Ψ, E r₀ (Y r (E r (E r' (X r' (E r₀ Ψ))))) = c • E r₀ Ψ := fun r r' => by
    obtain ⟨c, hc⟩ := loops r₀ _ ((y r).comp (.next r (.next r' (x r'))))
    exact ⟨c, fun Ψ => LinearMap.congr_fun hc Ψ⟩
  choose c hc using num
  have cz : ∀ r, c r r = z r := fun r => by
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, E r₀ Ψ ≠ 0 := by by_contra h; push_neg at h; exact ne r₀ (LinearMap.ext h)
    have a := hc r r Ψ
    rw [T] at a
    have b := LinearMap.congr_fun (hz r) Ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at b
    rw [b] at a
    exact (smul_left_injective F hΨ a).symm
  let D : Dial F R J (LinearMap.range (E r₀)) :=
    { put := fun r => E r ∘ₗ X r ∘ₗ (LinearMap.range (E r₀)).subtype
      get := fun r => (y' r)⁻¹ • ((E r₀).rangeRestrict ∘ₗ Y r ∘ₗ E r)
      ov := fun r r' => (y' r)⁻¹ * c r r'
      meet := fun r r' u => by
        apply Subtype.ext
        have := hc r r' u
        rw [fix] at this
        simp [this, smul_smul]
      real := fun r => mul_ne_zero (inv_ne_zero (y0 r)) (by rw [cz]; exact z0 r) }
  refine ⟨D, fun r => LinearMap.ext fun Ψ => ?_⟩
  have := LinearMap.congr_fun (hy r) Ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
  simp [D, Dial.reads, this, smul_smul, inv_mul_cancel₀ (y0 r)]

/-- Overlapping questions are overlapping readings. -/
theorem meet_ov {S : Type*} [AddCommGroup S] [Module F S] (D : Dial F R J S) (h : ∀ r, D.reads r = E r) {r r' : R} (o : Meet E r r') : D.ov r r' ≠ 0 := fun e => o (by
  ext Ψ; simp [← h, Dial.reads, D.meet, e])

/-- **Exactly one clock and one rest.** There is a division, and any two divisions differ by one change of basis of the rest that is the same at every reading, up to numbers without meaning. So the history of
    the rest is a fact about the universe and the questions. -/
theorem exactly_one (loops : Loops E) (twice : ∀ r, E r ∘ₗ E r = E r) (ne : ∀ r, E r ≠ 0) [Nonempty R] (l : ∀ r r', Relation.ReflTransGen (Meet E) r r') :
    (∃ (S : Submodule F J) (D : Dial F R J S), ∀ r, D.reads r = E r) ∧
    ∀ (S S' : Type*) [AddCommGroup S] [Module F S] [AddCommGroup S'] [Module F S'] (D : Dial F R J S) (D' : Dial F R J S'), (∀ r, D.reads r = E r) → (∀ r, D'.reads r = E r) →
      ∃ (U : S ≃ₗ[F] S') (z : R → F), (∀ r, z r ≠ 0) ∧ ∀ r Ψ, D'.get r Ψ = z r • U (D.get r Ψ) := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  refine ⟨⟨_, built loops twice ne r₀ (l r₀)⟩, fun S S' _ _ _ _ D D' h h' => ?_⟩
  haveI : Nonempty R := ⟨r₀⟩
  exact one_division (fun r Ψ => by rw [h, h']) fun r r' => Relation.ReflTransGen.mono (fun _ _ o => meet_ov D h o) (l r r')

#print axioms loops_of_dial
#print axioms walk
#print axioms built
#print axioms exactly_one
end Built
