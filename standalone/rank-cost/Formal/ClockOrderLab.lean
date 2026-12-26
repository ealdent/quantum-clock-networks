import Formal.ClockHinge
import Formal.ClockCHSH

/-!
Each party controls rows and incoming bond colors at its own sites. A
single private qubit at the second party handles missing or ambiguous
marks. Specify both permutations on every physical basis vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Point (n q : ℕ) [NeZero n] [Fact (2 < n)] := Wall.Space n q Unit × Bool
abbrev Vector (n q : ℕ) [NeZero n] [Fact (2 < n)] := Point n q → ℂ

variable (S : Split n) (r : Bool) (x : Rows n) (i : ZMod n)

def delta (q : ℕ) : ZMod q := if sees x i (go true i) then n else -(n:ZMod q)
def rotate (a : Wall.Paint n q) :=
  if r then Function.update a i (a i + delta x i q) else a

def pulse (z : Point n q) : Point n q :=
  ((rotate r z.1.2 i z.1.1, tap r i z.1.2),z.2)
def idle (z : Point n q) : Point n q := (z.1,if r then !z.2 else z.2)
def flip (z : Point n q) :=
  match mark S r z.1.2 with
  | none => idle r z
  | some j => pulse r j z

theorem undo_rotation (a : Wall.Paint n q) (p : x i ≠ none) :
    rotate r (tap r i x) i (rotate r x i a) = a := by
  cases r
  · rfl
  have d : delta (tap true i x) i q = -delta x i q := by
    simp only [delta,tap_target _ _ _ p]
    split_ifs <;> first | contradiction | rfl | rw [neg_neg]
  funext j
  by_cases k : j = i
  · subst j; simp [rotate,d]
  simp [rotate,k]

theorem pulse_twice (z : Point n q) (p : z.1.2 i ≠ none) :
    pulse r i (pulse r i z) = z := by
  simp [pulse,undo_rotation _ _ _ _ p]

theorem flip_twice : Function.Involutive (flip (q:=q) S r) := by
  intro z
  cases e : mark S r z.1.2 with
  | none =>
    have a : flip S r z = idle r z := by simp [flip,e]
    rw [a,flip,show mark S r (idle r z).1.2 = none from e]
    cases r <;> simp [idle]
  | some j =>
    have a : flip S r z = pulse r j z := by simp [flip,e]
    have b : mark S r (pulse r j z).1.2 = some j := (same_mark r j _ S).trans e
    rw [a,flip,b]
    exact pulse_twice r j z (chosen S r j e).2.1.1

def root (x : Rows n) (j : ZMod n) := x j ≠ none ∧ ∀ k, ¬ sees x j k

def atSite (j : ZMod n) : ℝ := if S.side j = r ∧ root x j then -1 else 1

def sign (z : Point n q) : ℝ :=
  (if r then Bell.sign z.2 else -1) * ∏ j, atSite S r z.1.2 j

theorem root_iff (k : eligible r x i) : root x i ↔ ¬ sees x i (go r i) := by
  refine ⟨fun a => a.2 _,fun a => ⟨k.1,?_⟩⟩
  intro j b
  rcases directions r i (sees_adj b) with h|h
  · exact a (h ▸ b)
  exact k.2 (h ▸ b)

theorem root_local {y : Rows n} (k : x i = y i) : root x i ↔ root y i := by
  simp only [root,k,sees,slot_congr k]

end ClockNetwork.OrderBell
