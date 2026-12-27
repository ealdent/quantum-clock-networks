import Formal.ClockBinError

/-!
An operational readout. A counter at each site forwards the incoming
value plus one modulo q, or starts at zero. Reading it only at each
hand gives its own history length modulo q.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

open Carrier Relation
variable (n q : ℕ) [NeZero n] [Fact (2 < n)]

def successor (v : Option (ZMod q)) := v.elim 0 (·+1)

def counter : Policy (graph n) (ZMod q) :=
  fun _ m => ∑ j, successor q (m.val j)

variable {n q}

def localTime (x : Word (graph n) (ZMod q)) (k : ZMod n) :=
  (sent x k).getD 0

variable {t j k : ZMod n} {x : Word (graph n) (ZMod q)}

theorem tally (v : Valid (counter n q) t x) (a : x k ≠ none) :
    localTime x k = ∑ j, successor q (slot x k j) := by
  obtain ⟨⟨m,y⟩,e⟩ := Option.ne_none_iff_exists'.mp a
  simp only [localTime,sent,slot,e,Option.map_some,Option.getD_some,Option.bind_some,
    v.honest.output k _ _ e]
  rfl

theorem local_zero (v : Valid (counter n q) t x) : localTime x t = 0 := by
  by_cases e : x t = none
  · rw [localTime,(sent_none x t).mpr e]; rfl
  rw [tally v e]
  exact sum_eq_zero fun j _ => by rw [v.empty]; rfl

theorem local_next (v : Valid (counter n q) t x) (s : sees x k j) :
    localTime x k = localTime x j + 1 := by
  rw [tally v (sees_active s),sum_eq_single_of_mem j (mem_univ _)]
  · rw [v.honest.contents _ _ s,localTime]
    obtain ⟨b,e⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none x j).mp (v.honest.cites s))
    rw [e]; rfl
  intro i _ e
  have h : slot x k i = none := not_not.mp (fun p => e (v.single p s))
  rw [h]; rfl

theorem linked_count (v : Valid (counter n q) t x) (r : Bool)
    (a : ReflTransGen (Goes (path r t) x) t k) :
    localTime x k = (ticks r t k : ZMod q) := by
  induction a with
  | refl => rw [local_zero v,ticks_self,Nat.cast_zero]
  | @tail j k _ e ih =>
    rw [local_next v e.2,ih,show j = prev r k from e.1.1,
      ← ticks_prev r (Ne.symm e.1.2),Nat.cast_add,Nat.cast_one]

def display (z : Base n (ZMod q)) (r : Bool) :=
  (localTime z.1.2 (z.2 r)).val

theorem display_eq {z : Base n (ZMod q)} (v : ValidAt (counter n q) z) (r : Bool) :
    display z r = reading z r % q := by
  rw [display,linked_count v.1 r (v.2 r).1,ZMod.val_natCast]; rfl

theorem display_full {z : Base n (ZMod q)} (v : ValidAt (counter n q) z)
    (r : Bool) (e : n ≤ q) : display z r = reading z r := by
  have p : reading z r < n := by unfold reading ticks; split <;> exact pos_lt ..
  rw [display_eq v r,Nat.mod_eq_of_lt (p.trans_le e)]

end ClockNetwork.Hands
