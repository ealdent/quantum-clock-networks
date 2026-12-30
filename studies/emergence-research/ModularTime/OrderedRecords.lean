import ModularTime.Vacuum

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

variable {ℓ : A →+ ℂ}

/-- Moving a bracket across a product, the cost of changing the order
only involves products with one fewer block. -/
theorem slide (p : Block S m a) (q : Chain S n j b)
    (lower : ∀ x, Chain S (m+n) j x → ℓ x = 0) :
    ℓ (a*b) = ℓ (b*a) := by
  induction q generalizing ℓ with
  | single q =>
    have z := lower _ (.single (.join p q))
    rwa [br,map_sub,sub_eq_zero] at z
  | @cons k l j x y u v ih =>
    have f := lower _ (by
      rw [← Nat.add_assoc]
      exact Chain.cons (Block.join p u) v)
    rw [br,sub_mul,map_sub,sub_eq_zero] at f
    let g : A →+ ℂ := ℓ.comp (AddMonoidHom.mulLeft x)
    have w : ℓ (x*(a*y)) = ℓ (x*(y*a)) := by
      apply ih (ℓ := g)
      intro c hc
      apply lower
      rw [Nat.add_left_comm]
      exact .cons u hc
    rw [← mul_assoc,f,mul_assoc,w,mul_assoc]

theorem chains_zero (V : Split S ℓ) (p : Chain S m i a)
    (data : ∀ k ≤ m, ∀ x, Record S k x → ℓ x = 0) :
    ℓ a = 0 := by
  induction m using Nat.strong_induction_on generalizing i a with
  | h m ih =>
    have low : ∀ k, k < m → ∀ j x, Chain S k j x → ℓ x = 0 :=
      fun k h _ _ q => ih k h q (fun i e => data i (e.trans h.le))
    clear ih
    induction i using Nat.strong_induction_on generalizing a with
    | h i prev =>
      cases p with
      | single h =>
        exact block_zero V h (data _ le_rfl)
          (fun k e _ b => low k e _ _ (.single b))
      | @cons s t j x y u v =>
        have := u.pos
        have := v.pos.1
        have l := low s (by omega) _ _ (.single u)
        have r := low t (by omega) _ _ v
        refine (V.separate x y l r (.inr ?_)).1
        intro t
        exact sub_eq_zero.mpr (slide (u.move _ (V.letters t)) v
          (fun _ h => prev j (by omega) h))

/-- Unit cost. All ordered complex moments to depth N from real signed
binary record correlations to the same depth, under spectral separation. -/
theorem ordered (V : Split S ℓ) (data : ∀ k ≤ n, ∀ x, Record S k x → ℓ x = 0)
    (h : Word S m a) (e : m ≤ n) : ℓ a = 0 :=
  chains_zero V h.chain (fun k z => data k (z.trans e))
end ModularTime.Words
