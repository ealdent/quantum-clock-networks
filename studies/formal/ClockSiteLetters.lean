import Formal.ClockSiteNoise

/-!
The two lab symbols are vacant, root, reading toward the other
lab, or reading away. Enumerating letters uses only legal rows.
This reduction retains every placement of the vacant interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

inductive Letter
  | vacant
  | start
  | toward
  | away
deriving DecidableEq

variable (r : Bool) (i : ZMod n) (x : Rows n)

def letter : Letter :=
  if eligible r x i then (if sees x i (go r i) then .toward else .start)
  else if x i = none then .vacant else .away

theorem vacant_iff : letter r i x = .vacant ↔ x i = none := by
  by_cases a : eligible r x i
  · simp [letter,a,a.1]; split <;> simp
  by_cases b : x i = none <;> simp [letter,a,b]

theorem start_iff : letter r i x = .start ↔ root x i := by
  by_cases a : eligible r x i
  · rw [root_iff r x i a]
    by_cases b : sees x i (go r i) <;> simp [letter,a,b]
  have k : ¬ root x i := fun h => a ⟨h.1,h.2 _⟩
  by_cases b : x i = none <;> simp [letter,a,b,k]

def allowed (l m : Letter) : Prop :=
  (l = .toward → m ≠ .vacant) ∧ (m = .toward → l ≠ .vacant) ∧
  (l ≠ .vacant → m ≠ .vacant → (l = .toward ↔ m ≠ .toward))

def A := letter false i x
def B := letter true (i+1) x

variable {t : ZMod n} {x} (v : Valid (fixed (graph n)) t x)
include v
theorem toward_iff : letter r i x = .toward ↔ sees x i (go r i) := by
  by_cases k : sees x i (go r i)
  · simp [letter,toward v k,k]
  by_cases a : eligible r x i <;> by_cases b : x i = none <;> simp [letter,a,k,b]

theorem allowed_pair : allowed (A i x) (B i x) := by
  unfold allowed A B
  simp only [ne_eq,vacant_iff,toward_iff false i v,toward_iff true (i+1) v,
    show go true (i+1) = i from undo false i]
  exact ⟨fun h => v.honest.cites h,fun h => v.honest.cites h,
    v.honest.pair i _ (neighbor false i)⟩

omit v
def d (v : Directions) (k : Bool) : Letter → ℝ
  | .vacant => if k then 1 else -1
  | .start => (v k).c
  | .toward => -(v k).c
  | .away => 1

def o (v : Directions) (k : Bool) : Letter → ℝ
  | .start | .toward => (v k).s
  | _ => 0

variable (x) (v : Directions) (k : Bool)

theorem read_letter : diag r i v k x = Bell.sign r * d v k (letter r i x) ∧
    off r i v k x = Bell.sign r * o v k (letter r i x) := by
  by_cases a : eligible r x i
  · by_cases h : sees x i (go r i) <;> simp [diag,off,letter,a,h,d,o]
  cases k <;> by_cases b : x i = none <;> simp [diag,off,letter,a,b,d,o]

end ClockNetwork.EdgeBell
