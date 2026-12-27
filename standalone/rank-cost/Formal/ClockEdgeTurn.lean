import Formal.ClockHinge

/-!
A matched root exchange reverses exactly one recorded edge. It preserves
the full active set, every other receipt and all local tests, moving
the root to the opposite endpoint. There are no payload registers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (r : Bool) (t i j : ZMod n) (x : Rows n)

def turned := tap (!r) (go r t) (tap r t x)
def cross := i = t ∧ j = go r t ∨ i = go r t ∧ j = t

@[simp] theorem turned_off : turned r t x i = none ↔ x i = none := by simp [turned]

theorem flipped (a : x t ≠ none) (b : x (go r t) ≠ none) (k : cross r t i j) :
    sees (turned r t x) i j ↔ ¬ sees x i j := by
  have d := (neighbor r t).ne
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [turned,unchanged _ _ _ _ _ (fun h => d h.1),tap_target _ _ _ a]
  have h := tap_target (!r) (go r j) (tap r j x)
    (mt (tap_off ..).mp b)
  rw [undo,unchanged r j (go r j) j _ (fun u => d u.1.symm)] at h
  exact h

theorem unflipped (k : ¬cross r t i j) : sees (turned r t x) i j ↔ sees x i j := by
  rw [turned,unchanged,unchanged]
  · exact fun a => k (.inl a)
  rw [undo]
  exact fun a => k (.inr a)

variable {r t x} (v : Valid (fixed (graph n)) t x) (b : x (go r t) ≠ none)
include v b

theorem contact (i j : ZMod n) (d : (graph n).Adj i j)
    (a : turned r t x i ≠ none) (c : turned r t x j ≠ none) :
    sees (turned r t x) i j ↔ ¬sees (turned r t x) j i := by
  have p := v.honest.pair i j d (mt (turned_off ..).mpr a) (mt (turned_off ..).mpr c)
  have h : cross r t j i ↔ cross r t i j := by unfold cross; tauto
  by_cases m : cross r t i j
  · rw [flipped _ _ _ _ _ (awake v b) b m,flipped _ _ _ _ _ (awake v b) b (h.mpr m),p]
  rw [unflipped _ _ _ _ _ m,unflipped _ _ _ _ _ (mt h.mp m),p]

theorem transferred (i j : ZMod n) (k : sees (turned r t x) i j) :
    slot (turned r t x) i j = sent (turned r t x) j := by
  have a : x j ≠ none := by
    by_cases h : cross r t i j
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact b
      exact awake v b
    exact v.honest.cites ((unflipped _ _ _ _ _ h).mp k)
  have c : sent (turned r t x) j ≠ none := mt (sent_none ..).mp (mt (turned_off ..).mp a)
  obtain ⟨u,d⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨w,h⟩ := Option.ne_none_iff_exists'.mp c
  rw [d,h,Subsingleton.elim u w]

theorem new_empty (j : ZMod n) : slot (turned r t x) (go r t) j = none := by
  by_contra k
  by_cases h : j = t
  · subst j
    exact (flipped _ _ _ _ _ (awake v b) b (.inr ⟨rfl,rfl⟩)).mp k (root_leads v b)
  have u : ¬ cross r t (go r t) j := by
    rintro (⟨e,_⟩|⟨_,e⟩)
    · exact (neighbor r t).ne e.symm
    exact h e
  exact h (v.single ((unflipped _ _ _ _ _ u).mp k) (root_leads v b))

theorem old_parent : ∃! j, sees (turned r t x) t j := by
  refine ⟨go r t,(flipped _ _ _ _ _ (awake v b) b (.inl ⟨rfl,rfl⟩)).mpr
    (fun k => k (v.empty _)),?_⟩
  intro j k
  by_contra h
  have u : ¬ cross r t t j := by
    rintro (⟨_,e⟩|⟨e,_⟩)
    · exact h e
    exact (neighbor r t).ne e
  exact (unflipped _ _ _ _ _ u).mp k (v.empty _)

theorem reroot : Valid (fixed (graph n)) (go r t) (turned r t x) := by
  refine ⟨⟨fun _ _ _ _ => Subsingleton.elim ..,transferred v b,contact v b⟩,?_⟩
  intro j p
  rw [Rule]
  split
  next a => subst j; exact new_empty v b
  next a =>
    by_cases d : j = t
    · subst j; exact old_parent v b
    have k (i) : ¬ cross r t j i := by simp [cross,d,a]
    simp only [unflipped _ _ _ _ _ (k _)]
    exact v.parent d (mt (turned_off ..).mpr p)

end ClockNetwork.OrderBell
