import Formal.ClockSiteFlip

/-!
Binary settings for the two neighboring clocks. A double receipt,
an outward receipt or an empty site gives a definite answer without
rejecting any trial.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Directions := Bool → Fresh.Axes

variable (r : Bool) (i : ZMod n) (v : Directions) (k : Bool)
def diag (x : Rows n) :=
  Bell.sign r * (if eligible r x i then
    (if sees x i (go r i) then -(v k).c else (v k).c)
  else if x i = none ∧ k = false then -1 else 1)

def off (x : Rows n) :=
  if eligible r x i then Bell.sign r * (v k).s else 0

theorem axes (x : Rows n) : diag r i v k x ^ 2 + off r i v k x ^ 2 = 1 := by
  have a : Bell.sign r ^ 2 = 1 := by cases r <;> norm_num [Bell.sign]
  unfold diag off
  split_ifs <;> simp [mul_pow,a,(v k).unit]

variable (z : StateSpace n q)

theorem constant_off : off r i v k (act r i z).2 = off r i v k z.2 := by
  by_cases h : eligible r z.2 i <;> simp [act,h,off]

theorem anti : off r i v k z.2 * (diag r i v k z.2 + diag r i v k (act r i z).2) = 0 := by
  by_cases h : eligible r z.2 i
  · have a := tap_target r i z.2 h.1
    by_cases b : sees z.2 i (go r i) <;> simp [diag,act,h,a,b]
  simp [off,h]

def observable : Bell.Block (StateSpace n q) where
  perm := act r i
  a z := diag r i v k z.2
  b z := off r i v k z.2
  twice := repeat_act r i
  unit z := axes r i v k z.2
  fixed := constant_off r i v k
  cancel := anti r i v k

theorem determined {x y : Rows n} (h : x i = y i) :
    diag r i v k x = diag r i v k y ∧ off r i v k x = off r i v k y := by
  have d : sees x i (go r i) ↔ sees y i (go r i) := by simp only [sees,slot_congr h]
  simp only [diag,off,local_flag r i h,d,h]
  trivial

theorem independent (l : Bool) :
    Bell.Independent (observable (q:=q) false i v k) (observable true (i+1) v l) := by
  have a (x : StateSpace n q) :=
    determined true (i+1) v l (untouched false i x _ (next_ne i).symm).1
  have b (x : StateSpace n q) :=
    determined false i v k (untouched true (i+1) x _ (next_ne i)).1
  exact ⟨fun z => separate false i z true (next_ne i),
    fun z => (a z).1,fun z => (a z).2,fun z => (b z).1,fun z => (b z).2⟩

def protocol [NeZero q] : Bell.Experiment (StateSpace n q) where
  A k := Bell.test (observable false i v k)
  B l := Bell.test (observable true (i+1) v l)
  commute k l := Bell.together _ _ (independent i v k l)

end ClockNetwork.EdgeBell
