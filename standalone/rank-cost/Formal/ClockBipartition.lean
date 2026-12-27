import Formal.ClockWallGround
import Formal.ClockArms

/-!
A second Bell experiment has no data bit. Split an even ring into two
labs by alternating sites. Each vertex and its incoming bond color
belong to the same lab. The partner of an even site is one step ahead.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

structure Split (n : ℕ) where
  side : ZMod n → Bool
  alt : ∀ i, side (i+1) = !side i

def standard (n : ℕ) [NeZero n] [Fact (2 < n)] (h : Even n) : Split n where
  side i := decide (pos 0 i % 2 = 1)
  alt i := by
    have a := forward 0 i
    obtain ⟨k,r⟩ := h
    by_cases b : pos 0 i % 2 = 1
    · simp [b]; omega
    simp [b]; omega

def go (r : Bool) (i : ZMod n) := if r then i-1 else i+1

variable (S : Split n) (r : Bool) (i : ZMod n)

omit [NeZero n] [Fact (2 < n)] in
theorem undo : go (!r) (go r i) = i := by cases r <;> simp [go]

omit [NeZero n] [Fact (2 < n)] in
theorem other : S.side (go r i) = !S.side i := by
  cases r
  · exact S.alt i
  have a := S.alt (i-1)
  rw [sub_add_cancel] at a
  change S.side (i-1) = _
  rw [a,Bool.not_not]

omit [NeZero n] in
theorem apart : go r i ≠ go (!r) i := by
  cases r
  · exact (diff i).symm
  exact diff i

theorem neighbor : (graph n).Adj i (go r i) := by
  cases r
  · exact Or.inr rfl
  exact Or.inl rfl

theorem directions {j : ZMod n} (p : (graph n).Adj i j) :
    j = go r i ∨ j = go (!r) i := by
  cases r
  · exact Or.symm p
  exact p

abbrev Rows (n : ℕ) [NeZero n] [Fact (2 < n)] := Word (graph n) Unit

def eligible (x : Rows n) (j : ZMod n) := x j ≠ none ∧ ¬ sees x j (go (!r) j)
def marked (x : Rows n) (j : ZMod n) :=
  S.side j = r ∧ eligible r x j ∧ ¬ eligible r x (go r (go r j))

def locate {V : Type} (P : V → Prop) : Option V :=
  if k : ∃! j, P j then some k.choose else none

def mark (x : Rows n) := locate (marked S r x)

theorem chosen {x : Rows n} (m : mark S r x = some i) : marked S r x i := by
  unfold mark locate at m
  split at m
  next h =>
    rw [← Option.some.inj m]
    exact h.choose_spec.1
  contradiction

omit [NeZero n] [Fact (2 < n)] in
theorem locate_some {V : Type} {P : V → Prop} {j : V} (a : P j) (b : ∀ i, P i → i = j) :
    locate P = some j := by
  have e : ∃! i, P i := ⟨j,a,b⟩
  rw [locate,dif_pos e,b _ e.choose_spec.1]

end ClockNetwork.OrderBell
