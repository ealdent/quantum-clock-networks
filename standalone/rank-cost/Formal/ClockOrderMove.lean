import Formal.ClockOrderAxes
import Formal.ClockEdgeTurn

/-!
The physical bond update is by the circumference modulo the number
of colors. The two readings differ by a single slide of the blank
ring, including at a wrap and on noncoprime rings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (S : Split n) (r : Bool) (t : ZMod n) (c : ZMod q)
variable {x : Rows n}
open Wall

def start (r : Bool) (c : ZMod q) :=
  if r then c-1 else c+1

def moved (r : Bool) (t : ZMod n) (c : ZMod q) := texture (go r t) (start r c)

variable (e : (n : ZMod q) ≠ 0)
include e

theorem step_color :
    Function.update (texture t c) (t+1) (texture t c (t+1) + n) =
    texture (t+1) (c+1) := by
  funext i
  by_cases k : i = t+1
  · subst i
    have a := pos_rev (next_ne t)
    rw [next_pos] at a
    rw [Function.update_self,color,texture]
    have b : (1:ZMod q) + (pos (t+1) t : ZMod q) = n := by
      rw [← Nat.cast_one (R:=ZMod q),← Nat.cast_add,a]
    rw [← b]
    ring
  rw [Function.update_of_ne k]
  exact (turn_color t c e).keep _ k

theorem back_color :
    Function.update (texture t c) t (texture t c t - n) =
    texture (t-1) (c-1) := by
  have a := step_color (t-1) (c-1) e
  rw [sub_add_cancel,sub_add_cancel] at a
  rw [← a,Function.update_self,add_sub_cancel_right,Function.update_idem,
    Function.update_eq_self]

theorem link :
    Bond (fixed (graph n)) (Wall.origin t c Unit) (moved r t c,blank _ _) := by
  cases r
  · exact Or.inr ⟨rfl,t,Or.inl (turn_color t c e),rfl,rfl⟩
  have a := turn_color (t-1) (c-1) e
  rw [sub_add_cancel,sub_add_cancel] at a
  exact Or.inr ⟨rfl,t-1,Or.inr a,rfl,rfl⟩

variable {S r t}
variable (v : Valid (fixed (graph n)) t x) (a : S.side t = r) (b : x (go r t) ≠ none)

include v a b in
omit e in
theorem pair_pulse (z : Point n q) (k : z.1.2 = x) :
    reverse S z = pulse (!r) (go r t) (pulse r t z) := by
  have h : reverse S z = flip S (!r) (flip S r z) := by
    cases r
    · rfl
    exact commute S z
  have m : mark S (!r) (flip S r z).1.2 = mark S (!r) x := by
    rw [← k]
    exact (preserves S r z).marked_site
  rw [h,flip,m,partner_marks v a b]
  simp only [flip,k,root_marks v a b]

include v a b in
theorem exchange :
    reverse S ((texture t c,x),false) = ((moved r t c,turned r t x),false) := by
  rw [pair_pulse v a b _ rfl]
  cases r
  · have u : sees (tap false t x) (go false t) (go true (go false t)) := by
      have d := (neighbor false t).ne.symm
      rw [unchanged _ _ _ _ _ (fun h => d h.1)]
      rw [show go true (go false t) = t from undo false t]
      exact root_leads v b
    change ((Function.update (texture t c) (t+1)
      (texture t c (t+1) + delta (tap false t x) (go false t) q),turned _ t x),false) = _
    rw [delta,if_pos u,step_color t c e]
    rfl
  have u : ¬ sees x t (go true t) := fun h => h (v.empty _)
  change ((Function.update (texture t c) t (texture t c t + delta x t q),
    turned _ t x),false) = _
  rw [delta,if_neg u,← sub_eq_add_neg,back_color t c e]
  rfl

end ClockNetwork.OrderBell
