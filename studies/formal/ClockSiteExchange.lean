import Formal.ClockSiteAxes

/-!
An isolated toggle always leaves the legal support. If both clocks
can move, exactly one is the root. Their joint change reroots at
the other and preserves every ground amplitude, for either parity of n.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {r : Bool} {i t : ZMod n} {x : Rows n}
variable {u : Wave n q} {z : StateSpace n q}
open Wall

theorem alone (a : Honest (fixed (graph n)) x) (h : eligible r x i) :
    ¬ Honest (fixed (graph n)) (tap r i x) := by
  intro b
  have d := (neighbor r i).ne
  have k := tap_target r i x h.1
  by_cases m : x (go r i) = none
  · exact b.cites (k.mpr (fun j => a.cites j m)) ((tap_off ..).mpr m)
  have p := b.pair i _ (neighbor r i) (mt (tap_off ..).mp h.1) (mt (tap_off ..).mp m)
  rw [unchanged _ _ _ _ _ (fun s => d s.1.symm),← a.pair i _ (neighbor r i) h.1 m] at p
  tauto

theorem solo (a : OrderBell.clean u) (w : Legal (fixed (graph n)) z) (h : eligible r z.2 i) :
    u (act r i z) = 0 := by
  obtain ⟨t,_,v⟩ := w
  apply a
  rintro ⟨j,_,b⟩
  rw [act,if_pos h] at b
  exact alone v.honest h b.honest

theorem toward (v : Valid (fixed (graph n)) t x) (p : sees x i (go r i)) :
    eligible r x i := ⟨sees_active p,fun k => apart r i (v.single p k)⟩

theorem endpoint (v : Valid (fixed (graph n)) t x) (a : eligible r x i)
    (b : eligible (!r) x (go r i)) : i = t ∨ go r i = t := by
  by_cases k : i = t
  · exact .inl k
  right
  by_contra m
  have w := advance v b m
  rw [undo] at w
  exact (v.honest.pair _ _ (neighbor ..) a.1 b.1).mp (advance v a k) w

variable (e : (n : ZMod q) ≠ 0) (c : ZMod q)
variable (v : Valid (fixed (graph n)) t x) (b : x (go r t) ≠ none)
include e v b

theorem exchange_at :
    act (!r) (go r t) (act r t (texture t c,x)) = (moved r t c,turned r t x) := by
  have a : eligible r x t := ⟨awake v b,fun k => k (v.empty _)⟩
  have d := (neighbor r t).ne.symm
  have h : eligible (!r) (tap r t x) (go r t) := by
    rw [local_flag _ _ (tap_other _ _ _ _ d)]
    exact toward v (by rw [undo]; exact root_leads v b)
  rw [act,act,if_pos a,if_pos h]
  cases r
  · have p : sees (tap false t x) (go false t) (go true (go false t)) := by
      rw [unchanged _ _ _ _ _ (fun s => d s.1),show go true (go false t) = t from undo false t]
      exact root_leads v b
    change (Function.update (texture t c) (t+1)
      (texture t c (t+1) + OrderBell.delta (tap false t x) (go false t) q),turned _ t x) = _
    rw [OrderBell.delta,if_pos p,step_color t c e]
    rfl
  have p : ¬ sees x t (go true t) := fun k => k (v.empty _)
  change (Function.update (texture t c) t (texture t c t + OrderBell.delta x t q),
    turned _ t x) = _
  rw [OrderBell.delta,if_neg p,← sub_eq_add_neg,back_color t c e]
  rfl

theorem preserved (k : OrderBell.constant u) :
    u (act (!r) (go r t) (act r t (texture t c,x))) = u (texture t c,x) := by
  rw [exchange_at e c v b]
  have a := same_value u e k (start r c) (reroot v b)
  exact a.trans ((k _ _ (link r t c e)).symm.trans (same_value u e k c v).symm)

omit v b
def both (i : ZMod n) (z : StateSpace n q) := act true (i+1) (act false i z)
def activePair (i : ZMod n) (x : Rows n) := eligible false x i ∧ eligible true x (i+1)

omit e in
theorem reversed (a : activePair i x) (p : Paint n q) :
    (both i (p,x)).2 = turned false i x := by
  have k : eligible true (tap false i x) (i+1) := by
    rw [local_flag _ _ (tap_other _ _ _ _ (next_ne i).symm)]
    exact a.2
  rw [both,act,act,if_pos a.1,if_pos k]
  rfl

omit e in
theorem opposite (w : Legal (fixed (graph n)) z) (a : activePair i z.2) :
    (sees z.2 i (i+1) ∧ sees (both i z).2 (i+1) i) ∨
    (sees z.2 (i+1) i ∧ sees (both i z).2 i (i+1)) := by
  obtain ⟨t,_,h⟩ := w
  rw [show (both i z).2 = turned false i z.2 from reversed a z.1]
  have k := h.honest.pair _ _ (neighbor false i) a.1.1 a.2.1
  rw [flipped false i (i+1) i z.2 a.1.1 a.2.1 (.inr ⟨rfl,rfl⟩),
      flipped false i i (i+1) z.2 a.1.1 a.2.1 (.inl ⟨rfl,rfl⟩)]
  change sees z.2 i (i+1) ↔ ¬ sees z.2 (i+1) i at k
  tauto

theorem matched (w : Legal (fixed (graph n)) z) (a : activePair i z.2)
    (k : OrderBell.constant u) : u (both i z) = u z := by
  obtain ⟨t,h,r⟩ := w
  have f : z.1 = texture t (z.1 t) := recover z.1 t fun j p => by
    rw [← mem_walls,h,mem_singleton]; exact p
  have d : z = (texture t (z.1 t),z.2) := Prod.ext f rfl
  rcases endpoint r a.1 a.2 with j|j
  · subst t
    rw [d]
    exact preserved e _ r a.2.1 k
  change i+1 = t at j
  subst t
  rw [d,both,separate _ _ _ _ (next_ne i)]
  have l : z.2 (go true (i+1)) ≠ none := by rw [show go true (i+1) = i from undo false i]; exact a.1.1
  simpa only [Bool.not_true,go,if_true,if_false,Bool.false_eq_true,add_sub_cancel_right] using
    (preserved e (z.1 (i+1)) r l k)

end ClockNetwork.EdgeBell
