import ModularTime.Words

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

inductive Combo (S : Set A) : ℕ → A → Prop
  | recd {n : ℕ} {a : A} : Record S n a → Combo S n a
  | diff {n : ℕ} {a b : A} : Combo S n a → Combo S n b → Combo S n (a-b)

theorem Combo.next (h : Combo S n b) (u : a ∈ S) :
    Combo S (n+1) (jb a b) := by
  induction h with
  | recd h => exact .recd (.next u h)
  | diff _ _ ia ib =>
    have d (x y : A) : jb a (x-y) = jb a x - jb a y := by
      unfold jb
      noncomm_ring
    rw [d]
    exact .diff ia ib

theorem Combo.read (h : Combo S n a) {ℓ : A →+ ℂ}
    (r : ∀ x, Record S n x → ℓ x = 0) : ℓ a = 0 := by
  induction h with
  | recd h => exact r _ h
  | diff _ _ ia ib => rw [map_sub,ia,ib,sub_zero]

/-- Odd Lie words act by anticommutator, even by commutator. -/
def act (n : ℕ) (a b : A) := if n%2 = 1 then jb a b else br a b

theorem act_join (m n : ℕ) (a b c : A) :
    act (m+n) (br a b) c = act m a (act n b c) - act n b (act m a c) := by
  have p : (m+n)%2 = 1 ↔ (m%2 = 1 ↔ ¬ n%2 = 1) := by omega
  unfold act
  rw [if_congr p rfl rfl]
  by_cases x : m%2 = 1 <;> by_cases y : n%2 = 1 <;>
    simp [x,y,jb,br] <;> noncomm_ring

theorem Block.act_combo (h : Block S m a) (r : Combo S n b) :
    Combo S (m+n) (act m a b) := by
  induction h generalizing n b with
  | one h => simpa only [Nat.one_add] using r.next h
  | @join k l x y _ _ ia ib =>
    rw [act_join]
    have u := ia (ib r)
    have v := ib (ia r)
    rw [← Nat.add_assoc] at u v
    rw [Nat.add_comm l k] at v
    exact .diff u v

theorem Block.odd_combo (h : Block S m a) (odd : m%2 = 1) :
    Combo S m (a+a) := by
  simpa only [act,if_pos odd,jb,one_mul,mul_one,Nat.add_zero] using
    h.act_combo (Combo.recd .nil)

theorem Block.odd_read (h : Block S m a) (odd : m%2 = 1) {ℓ : A →+ ℂ}
    (r : ∀ x, Record S m x → ℓ x = 0) : ℓ a = 0 := by
  have d := (h.odd_combo odd).read r
  rwa [map_add,← two_mul,mul_eq_zero,or_iff_right (two_ne_zero : (2:ℂ) ≠ 0)] at d

theorem Block.odd_next (h : Block S m b) (odd : m%2 = 1) (u : a ∈ S)
    {ℓ : A →+ ℂ} (r : ∀ x, Record S (m+1) x → ℓ x = 0) :
    ℓ (a*b) + ℓ (b*a) = 0 := by
  have d := ((h.odd_combo odd).next u).read r
  have f : jb a (b+b) = jb a b + jb a b := by unfold jb; noncomm_ring
  rwa [f,map_add,← two_mul,mul_eq_zero,or_iff_right (two_ne_zero : (2:ℂ) ≠ 0),
       jb,map_add] at d
end ModularTime.Words
