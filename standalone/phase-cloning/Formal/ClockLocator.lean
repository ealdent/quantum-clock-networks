import Formal.ClockBipartition

/-!
A lab looks for an eligible record followed two steps on by an
ineligible one. At most one site qualifies on either side. If both
matched sites are occupied, the two labs locate opposite ends.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {x : Rows n} {i t : ZMod n} {r : Bool} {S : Split n}
variable (v : Valid (fixed (graph n)) t x)
include v

theorem advance (a : eligible r x i) (k : i ≠ t) : sees x i (go r i) := by
  obtain ⟨j,b,_⟩ := v.parent k a.1
  rcases directions r i (sees_adj b) with h|h
  · rwa [← h]
  exact (a.2 (h ▸ b)).elim

theorem follows (a : x i ≠ none) (b : x (go r i) ≠ none) :
    eligible r x (go r i) ↔ sees x i (go r i) := by
  rw [eligible,undo,and_iff_right b]
  exact (v.honest.pair i _ (neighbor ..) a b).symm

theorem passes (a : sees x i (go r i)) : eligible r x (go r i) :=
  (follows v (sees_active a) (v.honest.cites a)).mpr a

theorem near (a : marked S r x i) : i = t ∨ go r i = t := by
  by_cases k : i = t
  · exact .inl k
  have u := advance v a.2.1 k
  exact .inr (by by_contra p; exact a.2.2 (passes v (advance v (passes v u) p)))

theorem pinpoint (a : marked S r x i) :
    i = if S.side t = r then t else go (!r) t := by
  rcases near v a with h|h
  · subst i; rw [if_pos a.1]
  subst t
  rw [other,a.1,if_neg (by cases r <;> decide : (!r) ≠ r),undo]

theorem located (a : marked S r x i) : mark S r x = some i :=
  locate_some a fun _ b => (pinpoint v b).trans (pinpoint v a).symm

theorem awake (a : x i ≠ none) : x t ≠ none :=
  fun d => a (congrFun (v.unbound (track n) d) i)

theorem root_leads (a : x (go r t) ≠ none) : sees x (go r t) t :=
  (v.honest.pair _ _ (neighbor r t).symm a (awake v a)).mpr
    (fun k => k (v.empty _))

theorem root_marks (s : S.side t = r) (a : x (go r t) ≠ none) :
    mark S r x = some t := by
  refine located v ⟨s,⟨awake v a,fun k => k (v.empty _)⟩,?_⟩
  intro b
  have k := (follows v a b.1).mp b
  have h := v.single k (root_leads v a)
  exact apart r (go r t) (h.trans (undo r t).symm)

theorem partner_marks (s : S.side t = r) (a : x (go r t) ≠ none) :
    mark S (!r) x = some (go r t) := by
  refine located v ⟨by rw [other,s],⟨a,?_⟩,?_⟩
  · rw [Bool.not_not]
    intro k
    exact apart r (go r t) ((v.single k (root_leads v a)).trans (undo r t).symm)
  rw [undo]
  intro b
  exact (follows v (awake v a) b.1).mp b (v.empty _)

theorem no_partner (s : S.side t = r) (a : x (go r t) = none) :
    mark S (!r) x = none := by
  by_contra k
  obtain ⟨j,h⟩ := Option.ne_none_iff_exists'.mp k
  have m := chosen _ _ _ h
  have d := pinpoint v m
  rw [s,if_neg (by cases r <;> decide : r ≠ !r),Bool.not_not] at d
  exact m.2.1.1 (by rw [d,a])

end ClockNetwork.OrderBell
