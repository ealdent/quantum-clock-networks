import Formal.ClockGrowth

/-!
Classify all possible new sites at any valid record, including the
boundary with only a single vacant site.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (t : ZMod n)

def grow (x y : Rows n) := ∃ i, Turn (fixed (graph n)) t i x y

theorem only_first (y : Rows n) : grow t (blank _ _) y ↔ y = rowAt t 1 0 := by
  constructor
  · rintro ⟨i,d⟩
    have h := (valid_blank _ _).up d
    have e : i = t := by
      by_contra k
      obtain ⟨j,c,_⟩ := h.parent k d.1.on
      exact h.honest.cites c ((d.1.elsewhere (sees_adj c).ne.symm).trans rfl)
    subst i
    exact d.1.2.symm.trans (first_write t).1.2
  rintro rfl
  exact ⟨t,first_write t⟩

theorem boundary {k a : ℕ} (p : k < n) (h : a < k) {i : ZMod n} {y : Rows n}
    (d : Turn (fixed (graph n)) t i (rowAt t k a) y) :
    k+1 < n ∧ (pos t i = n+a-k ∨ pos t i = a+1) := by
  have off := mt (occupied t p h i).mpr (not_not.mpr d.1.1.1)
  have v := (valid ..).up d
  have b : k+1 < n := by
    obtain ⟨j,o⟩ := vacancy v
    have u : j ≠ i := by rintro rfl; exact d.1.on o
    rw [d.1.elsewhere u] at o
    have z := mt (occupied t p h j).mpr (not_not.mpr o)
    have e : pos t j ≠ pos t i := fun k => u (pos_inj t k)
    omega
  have r : i ≠ t := by intro u; rw [u,here] at off; omega
  obtain ⟨j,f,_⟩ := v.parent r d.1.on
  have e := sees_adj f
  have z := v.honest.cites f
  rw [d.1.elsewhere e.ne.symm,occupied t p h] at z
  refine ⟨b,?_⟩
  rcases e with rfl|rfl
  · have u := pred_step r.symm
    omega
  have u := Circle.forward t i
  omega

theorem options {k a : ℕ} (p : k < n) (h : a < k) (y : Rows n) :
    grow t (rowAt t k a) y ↔ k+1 < n ∧
      (y = rowAt t (k+1) a ∨ y = rowAt t (k+1) (a+1)) := by
  constructor
  · rintro ⟨i,d⟩
    obtain ⟨u,b⟩ := boundary t p h d
    refine ⟨u,?_⟩
    have w := pos_eq t i
    rcases b with r|r
    · left
      rw [r] at w
      rw [← w] at d
      exact d.1.2.symm.trans (next_write t u h (.inl ⟨rfl,rfl⟩)).1.2
    right
    rw [r] at w
    rw [← w] at d
    exact d.1.2.symm.trans (next_write t u h (.inr ⟨rfl,rfl⟩)).1.2
  rintro ⟨u,rfl|rfl⟩
  · exact ⟨_, next_write t u h (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨_, next_write t u h (.inr ⟨rfl,rfl⟩)⟩

theorem apart {k a : ℕ} (p : k+1 < n) (h : a < k) :
    rowAt t (k+1) a ≠ rowAt t (k+1) (a+1) := by
  intro z
  have b := occupied t p (show a < k+1 by omega) (t + (↑(a+1:ℕ) : ZMod n))
  rw [z,occupied t p (show a+1 < k+1 by omega),pos_reach t (by omega : a+1 < n)] at b
  omega

end ClockNetwork.Layer
