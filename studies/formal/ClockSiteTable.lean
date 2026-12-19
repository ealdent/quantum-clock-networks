import Formal.ClockSiteLetters

/-!
The nine allowed local pairs give a linear combination of just
three counts. Matching roots, directed receipts and contacts can
all be tallied separately. Here the score is in full CHSH units.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

def points (v : Directions) (b : ℝ) (x y : Letter) :=
  let f := fun k l => -(d v k x * d v l y + b * o v k x * o v l y)
  Bell.chsh (f false false) (f false true) (f true false) (f true true)

def paired (v : Directions) (b : ℝ) :=
  (v false).c^2 + 2*(v false).c*(v true).c - (v true).c^2 +
    b*((v true).s^2 - (v false).s^2 - 2*(v false).s*(v true).s)

def extra (v : Directions) (b : ℝ) := paired v b - 2*(v true).c - 2*(v false).c + 2

def bit (p : Prop) : ℝ := if p then 1 else 0

variable (v : Directions) (b : ℝ)

omit [NeZero n] [Fact (2 < n)] in
theorem table (x y : Letter) (h : allowed x y) :
    points v b x y =
    2 + 2*((v true).c-1)*(bit (x=.start)+bit (y=.start)) +
        2*((v false).c-1)*(bit (x=.toward)+bit (y=.toward)) +
        extra v b * (bit (x=.start ∧ y≠.vacant)+bit (y=.start ∧ x≠.vacant)) := by
  cases x <;> cases y <;> simp [allowed] at h <;>
    simp [points,d,o,Bell.chsh,bit,extra,paired] <;> ring

variable (i : ZMod n) (x : Rows n)

theorem reading : row i v b x = points v b (A i x) (B i x) := by
  have p (k l) : cell i v b x k l =
      -(d v k (A i x) * d v l (B i x) + b * o v k (A i x) * o v l (B i x)) := by
    have a := read_letter false i x v k
    have h := read_letter true (i+1) x v l
    rw [cell,a.1,a.2,h.1,h.2,A,B]
    simp [Bell.sign,add_comm]
  simp only [row,p,points]

def contactAt (r : Bool) (i : ZMod n) (x : Rows n) := root x i ∧ x (go r i) ≠ none

theorem per_row {t : ZMod n} (h : Valid (fixed (graph n)) t x) :
    row i v b x = 2 + 2*((v true).c-1)*(bit (root x i)+bit (root x (i+1))) +
        2*((v false).c-1)*(bit (sees x i (i+1))+bit (sees x (i+1) i)) +
        extra v b * (bit (contactAt false i x)+bit (contactAt true (i+1) x)) := by
  rw [reading,table v b _ _ (allowed_pair i h)]
  simp only [A,B,contactAt,ne_eq,start_iff,vacant_iff,toward_iff _ _ h,
    show go true (i+1) = i from undo false i,show go false i = i+1 from rfl]
  rw [show go true (i+1) = i from undo false i]
  rfl

end ClockNetwork.EdgeBell
