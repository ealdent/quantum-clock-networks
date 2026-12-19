import Formal.ClockUnknown

/-!
Count only arrows certified in every admissible explanation of a
visible word. The decoder takes the settings and written outputs,
including the missing-output flag. It never reads colors or receipts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {t i j : ZMod n} {p : ZMod n → Bool} {x : Word (graph n) Bool}

def certain (p : ZMod n → Bool) (o : ZMod n → Option Bool) (i j : ZMod n) :=
  candidate p o i j ∧ ¬candidate p o j i

def inferred (p : ZMod n → Bool) (o : ZMod n → Option Bool) :=
  ∑ d : Bool, ∑ j, if certain p o (prev d j) j then (1:ℝ) else 0

def arrowsWritten (x : Word (graph n) Bool) :=
  ∑ d : Bool, ∑ j, if sees x j (prev d j) then (1:ℝ) else 0

theorem certain_iff (v : Valid (run (parity (graph n)) p) t x) :
    certain p (sent x) i j ↔ sees x j i ∧ ¬candidate p (sent x) j i := by
  constructor
  · rintro ⟨⟨u,y,w,e,h⟩,b⟩
    have a := (visible e j).mp (sees_active h)
    have g := (visible e i).mp (w.honest.cites h)
    exact ⟨(v.honest.pair j i (sees_adj h) a g).mpr (fun z => b ⟨_,_,v,rfl,z⟩),b⟩
  rintro ⟨d,m⟩; exact ⟨⟨_,_,v,rfl,d⟩,m⟩

theorem accounting (v : Valid (run (parity (graph n)) p) t x) :
    inferred p (sent x) + unclear p x = arrowsWritten x := by
  rw [inferred,unclear,arrowsWritten,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [certain_iff v]
  by_cases a : sees x j (prev d j) <;>
    by_cases b : candidate p (sent x) j (prev d j) <;> simp [a,b]

theorem one_arrow (v : Valid (run (parity (graph n)) p) t x) (k : ZMod n) :
    (∑ d : Bool, if sees x k (prev d k) then (1:ℝ) else 0) =
      if k ∈ (active x).erase t then 1 else 0 := by
  by_cases a : k ∈ (active x).erase t
  · obtain ⟨i,e,_⟩ := v.parent (mem_erase.mp a).1 (mem_active.mp (mem_erase.mp a).2)
    have m (r) : sees x k r ↔ r = i := ⟨fun g => v.single g e,by rintro rfl; exact e⟩
    rw [if_pos a,Fintype.sum_bool,m,m]
    rcases sees_adj e with rfl|rfl <;> simp [prev,diff,(diff k).symm]
  have h (d) : ¬sees x k (prev d k) := fun s =>
    a (mem_erase.mpr ⟨by rintro rfl; exact s (v.empty _),mem_active.mpr (sees_active s)⟩)
  simp [h,a]

theorem edge_count (v : Valid (run (parity (graph n)) p) t x) :
    arrowsWritten x = (↑((active x).card - 1) : ℝ) := by
  rw [arrowsWritten,sum_comm]
  simp only [one_arrow v,sum_boole,filter_mem_eq_inter,univ_inter]
  by_cases b : x t = none
  · rw [v.unbound (track n) b,active_blank]; simp
  rw [card_erase_of_mem (mem_active.mpr b)]

end ClockNetwork.Records
