import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

/-! A letter is a signed binary question. Use the unnormalized
Jordan map. Its iteration gives the signed record correlations. -/

def jb (a b : A) := a*b + b*a
def br (a b : A) := a*b - b*a

inductive Block (S : Set A) : ℕ → A → Prop
  | one {a : A} : a ∈ S → Block S 1 a
  | join {m n : ℕ} {a b : A} :
    Block S m a → Block S n b → Block S (m+n) (br a b)

/-- Number of letters, number of blocks, and product. -/
inductive Chain (S : Set A) : ℕ → ℕ → A → Prop
  | single {m : ℕ} {a : A} : Block S m a → Chain S m 1 a
  | cons {m n j : ℕ} {a b : A} :
    Block S m a → Chain S n j b → Chain S (m+n) (j+1) (a*b)

/-- Products of primitive letters. -/
inductive Word (S : Set A) : ℕ → A → Prop
  | one {a : A} : a ∈ S → Word S 1 a
  | cons {n : ℕ} {a b : A} : a ∈ S → Word S n b → Word S (n+1) (a*b)

/-- Signed record correlations in back-to-front form. -/
inductive Record (S : Set A) : ℕ → A → Prop
  | nil : Record S 0 1
  | next {n : ℕ} {a b : A} : a ∈ S → Record S n b → Record S (n+1) (jb a b)

theorem Block.pos (h : Block S m a) : 0 < m := by
  induction h with
  | one => exact Nat.zero_lt_one
  | join _ _ ih _ => omega

theorem Chain.pos (h : Chain S m i a) : 0 < m ∧ 0 < i := by
  cases h with
  | single h => exact ⟨h.pos, Nat.zero_lt_one⟩
  | cons s _ => exact ⟨Nat.add_pos_left s.pos _, Nat.zero_lt_succ _⟩

theorem Word.chain (h : Word S n a) : Chain S n n a := by
  induction h with
  | one h => exact .single (.one h)
  | cons h _ ih =>
    simpa only [Nat.one_add] using (Chain.cons (.one h) ih)

theorem Block.move (h : Block S m a) (u : A →+* A)
    (hs : ∀ x ∈ S, u x ∈ S) : Block S m (u a) := by
  induction h with
  | one h => exact .one (hs _ h)
  | join _ _ ia ib =>
    simpa only [br,map_sub,map_mul] using Block.join ia ib

theorem Chain.snoc (h : Chain S m i a) (q : Block S n b) :
    Chain S (m+n) (i+1) (a*b) := by
  induction h with
  | single h => exact .cons h (.single q)
  | cons h _ ih => simpa only [mul_assoc,Nat.add_assoc] using Chain.cons h ih

theorem jacobi (a b c : A) :
    br (br a b) c = br a (br b c) - br b (br a c) := by
  unfold br
  noncomm_ring
end ModularTime.Words
