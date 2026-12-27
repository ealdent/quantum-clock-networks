import Formal.ClockOrderLimit

/-!
Two single clocks suffice for a test with no data bit, private bit
or control of distant sites. A lab can only change its own row and
its own incoming color. The two labs use opposite directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (r : Bool) (i : ZMod n) (z : StateSpace n q)
def act : StateSpace n q :=
  if eligible r z.2 i then (rotate r z.2 i z.1, tap r i z.2) else z

theorem repeat_act : Function.Involutive (act (q:=q) r i) := by
  intro x
  by_cases h : eligible r x.2 i
  · have k := undo_rotation r x.2 i x.1 h.1
    simp [act,h,k]
  simp [act,h]

theorem untouched (j : ZMod n) (a : j ≠ i) :
    (act r i z).2 j = z.2 j ∧ (act r i z).1 j = z.1 j := by
  unfold act
  split
  · refine ⟨tap_other _ _ _ _ a,?_⟩
    cases r <;> simp [rotate,a]
  exact ⟨rfl,rfl⟩

theorem local_flag {x y : Rows n} (h : x i = y i) :
    eligible r x i ↔ eligible r y i := by
  simp only [eligible,h,sees,slot_congr h]

theorem same_output (u : StateSpace n q) (h : z.2 i = u.2 i) (k : z.1 i = u.1 i) :
    (act r i z).2 i = (act r i u).2 i ∧ (act r i z).1 i = (act r i u).1 i := by
  simp only [act,local_flag r i h]
  split
  · have d : OrderBell.delta z.2 i q = OrderBell.delta u.2 i q := by
      by_cases a : slot u.2 i (go true i) = none <;> simp [OrderBell.delta,sees,slot_congr h,a]
    constructor
    · simp [tap,h]
    cases r <;> simp [rotate,k,d]
  exact ⟨h,k⟩

theorem separate {j : ZMod n} (s : Bool) (a : i ≠ j) :
    act s j (act r i z) = act r i (act s j z) := by
  suffices h : ∀ l, (act s j (act r i z)).2 l = (act r i (act s j z)).2 l ∧
      (act s j (act r i z)).1 l = (act r i (act s j z)).1 l by
    exact Prod.ext (funext fun l => (h l).2) (funext fun l => (h l).1)
  intro l
  by_cases d : l = i
  · subst l
    have k := untouched s j z i a
    have p := same_output r i z _ k.1.symm k.2.symm
    have t := untouched s j (act r i z) i a
    exact ⟨t.1.trans p.1,t.2.trans p.2⟩
  have b := untouched r i z l d
  have c := untouched r i (act s j z) l d
  by_cases w : l = j
  · subst l
    have p := same_output s j _ z b.1 b.2
    exact ⟨p.1.trans c.1.symm,p.2.trans c.2.symm⟩
  have t := untouched s j (act r i z) l w
  have h := untouched s j z l w
  exact ⟨(t.1.trans b.1).trans (c.1.trans h.1).symm,(t.2.trans b.2).trans (c.2.trans h.2).symm⟩

end ClockNetwork.EdgeBell
