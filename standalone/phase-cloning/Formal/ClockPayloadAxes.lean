import Formal.ClockToggle
import Formal.ClockCHSH

/-!
One site checks its outgoing bit. Its neighbor checks the local slot
that could hold a copy. Neither measurement depends on a tag from another
site. All blank symbols have a specified outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Bell
structure Axes where
  c : ℝ
  s : ℝ
  unit : c^2 + s^2 = 1

variable (i : ZMod n) (v : Axes) (l : Bool)

def sendFlip (z : Basis n q) : Basis n q := (z.1,invert i z.2)
def readFlip (z : Basis n q) : Basis n q := (z.1,switch i (i+1) z.2)

def polarity (o : Option Bool) := Bell.sign (o.getD false)

theorem sign_sq (o : Option Bool) : polarity o ^ 2 = 1 := by
  unfold polarity; cases o.getD false <;> norm_num [Bell.sign]

theorem opposite {o : Option Bool} (k : o ≠ none) : polarity (toggle o) = -polarity o := by
  obtain ⟨b,rfl⟩ := Option.ne_none_iff_exists'.mp k
  cases b <;> norm_num [polarity,toggle,Bell.sign]

def left : Bell.Block (Basis n q) where
  perm := sendFlip i
  a z := if l then polarity (sent z.2 i) else if priorCopy i z.2 then 0 else 1
  b z := if l then 0 else if priorCopy i z.2 then 1 else 0
  twice z := by simp [sendFlip,inverted]
  unit z := by
    cases l <;> by_cases k : priorCopy i z.2 <;> simp [k,sign_sq]
  fixed z := by simp [sendFlip,priorCopy]
  cancel z := by
    cases l
    · by_cases k : sees z.2 i (i-1) <;> simp [sendFlip,priorCopy,k]
    simp

def right : Bell.Block (Basis n q) where
  perm := readFlip i
  a z := if copied i z.2 then Bell.sign l * v.s * polarity (slot z.2 (i+1) i) else 1
  b z := if copied i z.2 then v.c else 0
  twice z := by simp [readFlip,switched]
  unit z := by
    by_cases k : copied i z.2
    · have a : Bell.sign l ^ 2 = 1 := by cases l <;> norm_num [Bell.sign]
      rw [if_pos k,if_pos k,mul_pow,mul_pow,a,one_mul,sign_sq,mul_one,add_comm,v.unit]
    simp [k]
  fixed z := by simp [readFlip,copied]
  cancel z := by
    have a : copied i (readFlip i z).2 ↔ copied i z.2 := by simp [copied,readFlip]
    by_cases k : copied i z.2
    · rw [if_pos (a.mpr k),if_pos k,if_pos k]
      change _ * (_ + _ * polarity (slot (switch _ _ _) _ _)) = _
      rw [switch_slot,if_pos ⟨rfl,rfl⟩,opposite k,mul_neg,add_neg_cancel,mul_zero]
    rw [if_neg k,zero_mul]

theorem separate (r : Bool) :
    Independent (left (q:=q) i l) (right i v r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z; simp only [left,right,sendFlip,readFlip,commute i _ _ (next_ne i)]
  · intro z; simp [left,right,sendFlip,copied]
  · intro z; simp [left,right,sendFlip,copied]
  · intro z; simp [left,right,readFlip,priorCopy]
  · intro z; simp [left,right,readFlip,priorCopy]

def setup [NeZero q] : Experiment (Basis n q) where
  A b := Bell.test (left i b)
  B b := Bell.test (right i v b)
  commute b r := together _ _ (separate i v b r)

end ClockNetwork.Fresh
