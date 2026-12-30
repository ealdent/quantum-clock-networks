import ModularTime.LieRecords

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

/-- If two lower moments agree, the two orders of their shifted product
have opposite one-sided spectral support and matching atoms at zero.
The analytic proof of this implication is separate from the algebra. -/
structure Split (S : Set A) (ℓ : A →+ ℂ) where
  shift : ℝ → A →+* A
  letters : ∀ t x, x ∈ S → shift t x ∈ S
  separate : ∀ x y, ℓ x = 0 → ℓ y = 0 →
    ((∀ t, ℓ (shift t x*y) + ℓ (y*shift t x) = 0) ∨
     (∀ t, ℓ (shift t x*y) - ℓ (y*shift t x) = 0)) →
    ℓ (x*y) = 0 ∧ ℓ (y*x) = 0

variable {ℓ : A →+ ℂ}

/-- At each fixed total depth, first commute the primitive letter
through an arbitrary bracket. The odd and even cases use opposite signs. -/
theorem primitive (V : Split S ℓ) (u : a ∈ S) (h : Block S n b)
    (r : ∀ x, Record S (n+1) x → ℓ x = 0) (x : ℓ a = 0) (y : ℓ b = 0) :
    ℓ (br a b) = 0 := by
  have k : ℓ (a*b) = 0 ∧ ℓ (b*a) = 0 := by
    apply V.separate a b x y
    by_cases o : n%2 = 1
    · exact .inl (fun t => h.odd_next o (V.letters t _ u) r)
    right
    intro t
    have e := Block.join (Block.one (V.letters t _ u)) h
    rw [Nat.one_add] at e
    simpa only [br,map_sub] using e.odd_read (by omega) r
  rw [br,map_sub,k.1,k.2,sub_zero]

/-- Jacobi lets the left subtree shrink while preserving total depth. -/
theorem just_bracket (V : Split S ℓ) (p : Block S m a) (q : Block S n b)
    (r : ∀ x, Record S (m+n) x → ℓ x = 0)
    (prev : ∀ k, k < m+n → ∀ x, Block S k x → ℓ x = 0) :
    ℓ (br a b) = 0 := by
  induction p generalizing n b with
  | one u =>
    have := q.pos
    rw [Nat.one_add] at r
    exact primitive V u q r (prev 1 (by omega) _ (.one u)) (prev n (by omega) _ q)
  | @join k l x y hx hy ia ib =>
    have fa := ia (Block.join hy q)
      (by rwa [← Nat.add_assoc])
      (by rwa [← Nat.add_assoc])
    have fb := ib (Block.join hx q)
      (by rwa [← Nat.add_assoc, Nat.add_comm l k])
      (by rwa [← Nat.add_assoc, Nat.add_comm l k])
    rw [jacobi,map_sub,fa,fb,sub_zero]

theorem block_zero (V : Split S ℓ) (p : Block S m a)
    (r : ∀ x, Record S m x → ℓ x = 0)
    (prev : ∀ k, k < m → ∀ x, Block S k x → ℓ x = 0) :
    ℓ a = 0 := by
  cases p with
  | one h => exact (Block.one h).odd_read rfl r
  | join h q => exact just_bracket V h q r prev
end ModularTime.Words
