import Formal.ClockOrder

/-!
A second Hamiltonian. Exactly one particle is present. It can hop between
neighbouring empty sites. At an activation the particle site must record
no predecessor, and every other site must record exactly one. This is a
local test. Neither a source vertex nor a schedule is fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

abbrev State (G : SimpleGraph V) (B : Type) := V × Word G B

/-- Which local snapshots are admissible for an occupied site? -/
def Rule (t : V) (x : Word G B) (i : V) : Prop :=
  if i = t then ∀ j, slot x i j = none else ∃! j, sees x i j

structure Valid (f : Policy G B) (t : V) (x : Word G B) : Prop where
  honest : Honest f x
  count : ∀ i, x i ≠ none → Rule t x i

def Turn (f : Policy G B) (t i : V) (x y : Word G B) : Prop :=
  Move f i x y ∧ Rule t y i

def Link (f : Policy G B) (a b : State G B) : Prop :=
  (a.1 = b.1 ∧ ∃ i, Turn f a.1 i a.2 b.2 ∨ Turn f a.1 i b.2 a.2) ∨
    (a.2 = b.2 ∧ G.Adj a.1 b.1 ∧ a.2 a.1 = none ∧ a.2 b.1 = none)

variable {f : Policy G B} {x y : Word G B} {t i j : V} {a b : State G B}

theorem Rule.same (h : x i = y i) (r : Rule t x i) : Rule t y i := by
  simpa only [Rule,sees,slot_congr h] using r

theorem valid_blank (f : Policy G B) (t : V) : Valid f t (blank G B) :=
  ⟨honest_blank _,fun _ h => (h rfl).elim⟩

theorem Valid.empty (h : Valid f t x) (j : V) : slot x t j = none := by
  by_cases n : x t = none
  · exact slot_none n j
  exact (show ∀ j, slot x t j = none by simpa [Rule] using h.count t n) j

theorem Valid.parent (h : Valid f t x) (ne : i ≠ t) (on : x i ≠ none) : ∃! j, sees x i j := by
  simpa [Rule,ne] using h.count i on

theorem Valid.single (h : Valid f t x) {k : V} (u : sees x i j) (v : sees x i k) : j = k := by
  have n : i ≠ t := by rintro rfl; exact u (h.empty _)
  exact (h.parent n (sees_active u)).unique u v

theorem Valid.up (h : Valid f t x) (m : Turn f t i x y) : Valid f t y := by
  refine ⟨by rw [← m.1.2]; exact h.honest.write m.1.1,fun j on => ?_⟩
  by_cases k : j = i
  · subst j; exact m.2
  exact Rule.same (m.1.elsewhere k).symm (h.count j (by rwa [← m.1.elsewhere k]))

theorem Valid.down (h : Valid f t y) (m : Move f i x y) : Valid f t x := by
  refine ⟨by rw [← m.restore]; exact h.honest.clear m.unseen,fun j on => ?_⟩
  have k : j ≠ i := by rintro rfl; exact on m.1.1
  exact Rule.same (m.elsewhere k) (h.count j (by rwa [m.elsewhere k]))

theorem Valid.relocate (h : Valid f t x) (u : x t = none) (v : x j = none) :
    Valid f j x := by
  refine ⟨h.honest,fun i on => ?_⟩
  have n : i ≠ t := by rintro rfl; contradiction
  have e : i ≠ j := by rintro rfl; contradiction
  simpa [Rule,e] using h.parent n on

theorem Link.symm (h : Link f a b) : Link f b a := by
  rcases h with ⟨e,i,k⟩ | ⟨e,g,u,v⟩
  · exact Or.inl ⟨e.symm,i,by rw [← e]; exact Or.symm k⟩
  right; rw [← e]
  exact ⟨rfl,g.symm,v,u⟩

theorem Link.preserves (h : Link f a b) (v : Valid f a.1 a.2) : Valid f b.1 b.2 := by
  rcases h with ⟨e,i,k|k⟩ | ⟨e,_,u,w⟩
  · rw [← e]; exact v.up k
  · rw [← e]; exact v.down k.1
  rw [← e]; exact v.relocate u w

theorem Link.iff_valid (h : Link f a b) : Valid f a.1 a.2 ↔ Valid f b.1 b.2 :=
  ⟨h.preserves,h.symm.preserves⟩

/-- A connected graph of degree at most two. -/
structure Track (G : SimpleGraph V) : Prop where
  joined : ∀ P : V → Prop, (∃ i, P i) → (∀ i j, P i → G.Adj i j → P j) → ∀ j, P j
  narrow : ∀ i j k, G.Adj i j → G.Adj i k → j ≠ k → ∀ l, G.Adj i l → l = j ∨ l = k

end ClockNetwork.Token
