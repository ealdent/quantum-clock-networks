import Formal.ClockWall

/-!
A hop repairs the defect at i while creating one at i+1. Only the
bond color between them can change. This definition makes sense with
arbitrarily many defects, and even on incompatible record words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} {t i j : ZMod n} {a b : Paint n q}
variable {x y : Word (graph n) B} {f : Policy (graph n) B}

structure Slide (i : ZMod n) (a b : Paint n q) : Prop where
  old : broken a i
  next : ¬ broken a (i+1)
  gone : ¬ broken b i
  new : broken b (i+1)
  keep : ∀ j, j ≠ i+1 → a j = b j

omit [NeZero n] [Fact (2 < n)] in
theorem Slide.elsewhere (m : Slide i a b) (p : j ≠ i) (r : j ≠ i+1) :
    broken a j ↔ broken b j := by
  have e : j+1 ≠ i+1 := fun u => p (add_right_cancel u)
  rw [broken,broken,m.keep _ e,m.keep _ r]

omit [Fact (2 < n)] in
theorem Slide.exact (m : Slide i a b) : walls a = {i} ↔ walls b = {i+1} := by
  constructor
  · intro e; ext j
    rw [mem_walls,mem_singleton]
    by_cases k : j = i+1
    · subst j; exact iff_of_true m.new rfl
    have p : ¬broken b j := by
      by_cases d : j = i
      · subst j; exact m.gone
      rw [← m.elsewhere d k,← mem_walls,e,mem_singleton]; exact d
    exact iff_of_false p k
  intro e; ext j
  rw [mem_walls,mem_singleton]
  by_cases k : j = i
  · subst j; exact iff_of_true m.old rfl
  have p : ¬broken a j := by
    by_cases d : j = i+1
    · subst j; exact m.next
    rw [m.elsewhere k d,← mem_walls,e,mem_singleton]; exact d
  exact iff_of_false p k

theorem turn_color (i : ZMod n) (c : ZMod q) (p : (n:ZMod q) ≠ 0) :
    Slide i (texture i c) (texture (i+1) (c+1)) := by
  refine ⟨(seam ..).mpr p,not_not.mpr (step _ (next_ne i).symm),
    not_not.mpr (step _ (next_ne i)),(seam ..).mpr p,?_⟩
  intro j e
  rw [texture,texture,show pos j (i+1) = pos j i + 1 from
    (forward j i).resolve_right (fun h => e ((pos_zero ..).mp h.2))]
  push_cast; ring

abbrev Space (n q : ℕ) [NeZero n] [Fact (2 < n)] (B : Type) :=
  Paint n q × Word (graph n) B

def limitAt (a : Paint n q) (x : Word (graph n) B) (i : ZMod n) :=
  if broken a i then ∀ j, slot x i j = none else ∃! j, sees x i j

def Write (f : Policy (graph n) B) (a : Paint n q) (i : ZMod n)
    (x y : Word (graph n) B) := Move f i x y ∧ limitAt a y i

def Bond (f : Policy (graph n) B) (v w : Space n q B) :=
  (v.1 = w.1 ∧ ∃ i, Write f v.1 i v.2 w.2 ∨ Write f v.1 i w.2 v.2) ∨
  (v.2 = w.2 ∧ ∃ i, (Slide i v.1 w.1 ∨ Slide i w.1 v.1) ∧
    v.2 i = none ∧ v.2 (i+1) = none)

def Legal (f : Policy (graph n) B) (z : Space n q B) :=
  ∃ i, walls z.1 = {i} ∧ Valid f i z.2

theorem permitted (p : walls a = {t}) : limitAt a x i ↔ Rule t x i := by
  rw [limitAt,Rule,← mem_walls,p,mem_singleton]
  split_ifs <;> rfl

theorem write_eq (p : walls a = {t}) : Write f a i x y ↔ Turn f t i x y := by
  rw [Write,Turn,permitted p]

theorem Bond.symm {v w : Space n q B} (h : Bond f v w) : Bond f w v := by
  rcases h with ⟨k,i,e⟩ | ⟨k,i,e,p,d⟩
  · exact Or.inl ⟨k.symm,i,by rw [← k]; exact Or.symm e⟩
  exact Or.inr ⟨k.symm,i,Or.symm e,k ▸ p,k ▸ d⟩

theorem Bond.preserves {v w : Space n q B} (h : Bond f v w) (k : Legal f v) :
    Legal f w := by
  obtain ⟨t,p,d⟩ := k
  rcases h with ⟨e,i,g⟩ | ⟨e,i,g,r,s⟩
  · refine ⟨t,e ▸ p,?_⟩
    rw [write_eq p,write_eq p] at g
    exact g.elim d.up (fun q => d.down q.1)
  rw [Legal,← e]
  rcases g with u|u
  · have a := mem_walls.mpr u.old
    rw [p,mem_singleton] at a
    subst t; exact ⟨_,u.exact.mp p,d.relocate r s⟩
  have a := mem_walls.mpr u.new
  rw [p,mem_singleton] at a
  subst t; exact ⟨_,u.exact.mpr p,d.relocate s r⟩

end ClockNetwork.Wall
