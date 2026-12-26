import Formal.ClockOrderParity

/-!
Locality on the full tensor product. If two inputs agree on a lab's
registers then so do the outputs of that lab, and its sign agrees. All
registers on the opposite side are unchanged.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable (S : Split n) (r : Bool)
structure Agree (z w : Point n q) : Prop where
  row : ∀ j, S.side j = r → z.1.2 j = w.1.2 j
  paint : ∀ j, S.side j = r → z.1.1 j = w.1.1 j
  bit : r = true → z.2 = w.2

variable {S r} {z w : Point n q}

theorem Agree.symm (a : Agree S r z w) : Agree S r w z :=
  ⟨fun i k => (a.row i k).symm,fun i k => (a.paint i k).symm,fun k => (a.bit k).symm⟩

theorem Agree.trans {u : Point n q} (a : Agree S r z w) (b : Agree S r w u) :
    Agree S r z u :=
  ⟨fun i k => (a.row i k).trans (b.row i k),fun i k => (a.paint i k).trans (b.paint i k),
    fun k => (a.bit k).trans (b.bit k)⟩

theorem Agree.all (a : Agree S false z w) (b : Agree S true z w) : z = w := by
  refine Prod.ext (Prod.ext ?_ ?_) (b.bit rfl)
  · funext j; cases h : S.side j
    · exact a.paint j h
    exact b.paint j h
  funext j; cases h : S.side j
  · exact a.row j h
  exact b.row j h

theorem Agree.diagonal (a : Agree S r z w) : sign S r z = sign S r w := by
  rw [sign,sign]
  congr 1
  · split
    next h => rw [a.bit h]
    rfl
  refine prod_congr rfl fun i _ => ?_
  by_cases t : S.side i = r
  · simp only [atSite,root_local _ _ (a.row i t)]
  simp [atSite,t]

theorem Agree.marked_site (a : Agree S r z w) : mark S r z.1.2 = mark S r w.1.2 := by
  have k (j) (s : S.side j = r) : eligible r z.1.2 j ↔ eligible r w.1.2 j := by
    simp only [eligible,a.row j s,sees,slot_congr (a.row j s)]
  unfold mark
  congr 1; funext i; apply propext
  by_cases s : S.side i = r
  · have t : S.side (go r (go r i)) = r := by rw [other,other,Bool.not_not,s]
    rw [marked,marked,k _ s,k _ t]
  simp [marked,s]

theorem Agree.after (a : Agree S r z w) : Agree S r (flip S r z) (flip S r w) := by
  rw [flip,flip,a.marked_site]
  cases e : mark S r w.1.2 with
  | none =>
    exact ⟨a.row,a.paint,fun k => by simp [idle,a.bit k]⟩
  | some i =>
    have t := (chosen _ _ _ e).1
    refine ⟨?_,?_,a.bit⟩
    · intro j b
      by_cases d : j = i
      · subst j; simp [pulse,tap,a.row i t]
      simp [pulse,tap,d,a.row j b]
    intro j b
    have f : delta z.1.2 i q = delta w.1.2 i q := by
      by_cases h : slot w.1.2 i (go true i) = none <;>
        simp [delta,sees,slot_congr (a.row i t),h]
    by_cases d : j = i
    · subst j; cases r <;> simp [pulse,rotate,f,a.paint i t]
    cases r <;> simp [pulse,rotate,d,a.paint j b]

theorem preserves (S : Split n) (r : Bool) (z : Point n q) :
    Agree S (!r) (flip S r z) z := by
  cases e : mark S r z.1.2 with
  | none =>
    rw [flip,e]
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
    cases r <;> simp [idle]
  | some i =>
    have u (j) (a : S.side j = !r) : j ≠ i := by
      rintro rfl
      rw [(chosen _ _ _ e).1] at a
      cases r <;> contradiction
    rw [flip,e]
    refine ⟨fun j a => tap_other r i j _ (u _ a),?_,fun _ => rfl⟩
    intro j a
    cases r <;> simp [pulse,rotate,u _ a]

theorem commute (S : Split n) (z : Point n q) :
    flip S true (flip S false z) = flip S false (flip S true z) :=
  Agree.all ((preserves S true _).trans (preserves S true z).symm.after)
    ((preserves S false z).after.trans (preserves S false _).symm)

end ClockNetwork.OrderBell
