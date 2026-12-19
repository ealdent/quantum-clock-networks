import Formal.ClockCalibration
import Formal.ClockEnergySplit

/-!
The count of active clocks is a coarse observable. Every basis state
either pays a penalty or touches a transition that changes it, even
when the positions of the two hands are wrong.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} (f : Policy (graph n) B)

def depth (z : Base n B) := (active z.1.2).card

theorem first_change (t : ZMod n) (p : Places n) :
    ∃ y m, Link2 f ((t,blank (graph n) B),p) y m ∧ depth y ≠ 0 := by
  let x := blank (graph n) B
  have a : Move f t x (write f x t) := ⟨ready_blank ..,rfl⟩
  have b : Rule t (write f x t) t := by
    simp only [Rule]
    intro j; simp [slot_write,x,sent,blank]
  exact ⟨_,_,Link2.turn ⟨a,b⟩,by unfold depth; exact a.size.trans_ne (Nat.succ_ne_zero _)⟩

theorem last_change (t : ZMod n) (x : Word (graph n) B) (p : Places n)
    (v : Valid f t x) (h : x ≠ blank (graph n) B) :
    ∃ y m, Link2 f y ((t,x),p) m ∧ depth y ≠ depth ((t,x),p) := by
  have k := v.built (track n)
  cases k with
  | start => exact (h rfl).elim
  | @add z i _ _ e =>
    have a : Move f i z (write f z i) := ⟨e,rfl⟩
    obtain ⟨q,rfl⟩ := take_left t (write f z i) i p
    exact ⟨_,_,Link2.turn ⟨a,v.count i a.on⟩,by
      change (active z).card ≠ (active (write f z i)).card
      rw [a.size]; omega⟩

theorem touches (z : Base n B) (v : Valid f z.1.1 z.1.2) :
    ∃ y m, (if depth z = 0 then Link2 f z y m else Link2 f y z m) ∧
      depth y ≠ depth z := by
  obtain ⟨⟨t,x⟩,p⟩ := z
  by_cases k : x = blank (graph n) B
  · subst x
    simp only [depth,active_blank,card_empty,if_true]
    exact first_change f _ _
  have e : depth ((t,x),p) ≠ 0 := by
    intro d
    apply k; funext i; apply inactive.mp
    have w : active x = ∅ := card_eq_zero.mp d
    simp [w]
  simp only [if_neg e]
  exact last_change f _ _ _ v k

theorem defect (z : Base n B) (bad : ¬Valid f z.1.1 z.1.2) :
    1 ≤ penalty2 f z :=
  (penalty_one f z.1 bad).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => miss_nn ..))

end ClockNetwork.Hands
