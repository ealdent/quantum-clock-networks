import Formal.ClockOrderMove

/-!
The private bit flags a missing mark on the odd sublattice. If instead
the even partner is absent, moving the odd root alone would create a
receipt pointing at a blank. Neither branch can contribute interference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Wall
variable {S : Split n} {t : ZMod n} {x : Rows n}

def available (S : Split n) (z : State (graph n) Unit) :=
  z.2 (go (S.side z.1) z.1) ≠ none

def live (z : Point n q) := z.2 = false ∧ Legal (fixed (graph n)) z.1

theorem second_idle (z : Point n q) (d : z.2 = false) (h : mark S true z.1.2 = none) :
    ¬ live (reverse S z) := by
  have k := (preserves S false z).marked_site
  have m : mark S true (flip S false z).1.2 = none := k.trans h
  have a : (flip S false z).2 = false := ((preserves S false z).bit rfl).trans d
  intro r
  have b := r.1
  rw [reverse,flip,m] at b
  simp [idle,a] at b

theorem missed (a : Paint n q) (v : Valid (fixed (graph n)) t x)
    (d : ¬ available S (t,x)) : ¬ live (reverse S ((a,x),false)) := by
  have e : x (go (S.side t) t) = none := not_not.mp d
  cases s : S.side t with
  | false =>
    rw [s] at e
    exact second_idle _ rfl (no_partner v s e)
  | true =>
    rw [s] at e
    have h : mark S false x = none := no_partner v s e
    cases m : mark S true x with
    | none => exact second_idle _ rfl m
    | some i =>
      have k := chosen S true i m
      have u : i = t := (pinpoint v k).trans (if_pos s)
      subst i
      have eq : flip S false ((a,x),false) = ((a,x),false) := by simp [flip,h,idle]
      rw [reverse,eq,flip,show mark S true ((a,x),false).1.2 = some t from m]
      rintro ⟨_,j,_,b⟩
      have p : sees (tap true t x) t (go true t) :=
        (tap_target _ _ _ k.2.1.1).mpr (fun h => h (v.empty _))
      exact b.honest.cites p ((tap_off ..).mpr e)

theorem live_turn (e : (n:ZMod q) ≠ 0) (c : ZMod q)
    (v : Valid (fixed (graph n)) t x) :
    live (reverse S ((texture t c,x),false)) ↔ available S (t,x) := by
  refine ⟨fun h => by by_contra d; exact missed _ v d h,fun a => ?_⟩
  have b : x (go (S.side t) t) ≠ none := a
  rw [exchange c e v (S:=S) rfl b]
  exact ⟨rfl,_,one _ _ e,reroot v b⟩

end ClockNetwork.OrderBell
