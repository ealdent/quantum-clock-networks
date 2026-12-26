import Formal.ClockLevels

/-!
Every horizontal and vertical step in the triangle is a legal write
of the physical clock. This includes the first write from the blank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {t : ZMod n} {x y : Rows n} {i : ZMod n}

theorem add_site (v : Valid (fixed (graph n)) t x) (w : Valid (fixed (graph n)) t y)
    (off : x i = none) (on : y i ≠ none)
    (a : ∀ j, j ≠ i → (y j ≠ none ↔ x j ≠ none))
    (b : ∀ j, j ≠ i → ∀ l, sees y j l ↔ sees x j l) :
    Turn (fixed (graph n)) t i x y := by
  have eq : clear y i = x := by
    apply unit_word_ext
    constructor
    · intro j
      by_cases h : j = i
      · subst j; rw [clear_self,off]
      rw [clear_ne y h,a j h]
    intro j l
    by_cases h : j = i
    · subst j; simp [sees,slot_none (clear_self y i),slot_none off]
    have c := b j h l
    unfold sees at c ⊢
    rwa [slot_congr (clear_ne y h)]
  have last (j : ZMod n) : slot y j i = none := by
    by_contra d
    have p : j ≠ i := (sees_adj (show sees y j i from d)).ne
    exact v.honest.cites ((b j p i).mp d) off
  exact ⟨eq ▸ w.honest.remove on last,w.count _ on⟩

theorem first_write (t : ZMod n) :
    Turn (fixed (graph n)) t t (blank _ _) (rowAt t 1 0) := by
  have p : 1 < n := lt_trans (by decide) (Fact.out : 2 < n)
  refine add_site (valid_blank ..) (valid ..) rfl ?_ ?_ ?_
  · rw [occupied t p (by decide : 0 < 1),here]; omega
  · intro j e
    have a := pos_positive (Ne.symm e)
    have b := pos_lt t j
    rw [occupied t p (by decide : 0 < 1)]
    change _ ↔ (none : Option _) ≠ none
    simp; omega
  intro j e l
  rw [reads t p (by decide : 0 < 1)]
  have b := pos_lt t j
  simp only [sees,slot_none (show blank (graph n) Unit j = none from rfl),ne_eq,
    not_true_eq_false,iff_false]
  omega

theorem next_write (t : ZMod n) {k a b d : ℕ} (p : k+1 < n) (h : a < k)
    (z : (b = a ∧ d = n+a-k) ∨ (b = a+1 ∧ d = a+1)) :
    Turn (fixed (graph n)) t (t+d) (rowAt t k a) (rowAt t (k+1) b) := by
  have r : d < n := by omega
  have y := pos_reach t r
  have f := occupied t (show k < n by omega) h
  have g := occupied t p (show b < k+1 by omega)
  refine add_site (valid ..) (valid ..) (not_not.mp ?_) ?_ ?_ ?_
  · intro c; have w := (f _).mp c; rw [y] at w; omega
  · rw [g,y]; omega
  · intro j e
    have w : pos t j ≠ d := fun c => e (pos_inj t (c.trans y.symm))
    rw [g,f]; omega
  intro j e l
  have w : pos t j ≠ d := fun c => e (pos_inj t (c.trans y.symm))
  rw [reads t p (show b < k+1 by omega),reads t (show k < n by omega) h]
  have q : pos t j ≤ b ↔ pos t j ≤ a := by omega
  have o : n+b-(k+1) < pos t j ↔ n+a-k < pos t j := by omega
  rw [q,o]

end ClockNetwork.Layer
