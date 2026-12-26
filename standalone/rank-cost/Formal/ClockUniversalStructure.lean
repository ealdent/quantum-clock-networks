import Formal.ClockUniversalPropagation

/-!
The compression of any common observable to the valid
clock cells is diagonal in the dial pair and word. The
same ancillary block occurs at all five words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (p q : Choice d) (r s : Y → ℂ)
include d2 t
theorem diagonal_cell (l : Flags) (h : valid l) :
    entry L T p q l l r s = entry L T p q start start r s := by
  rcases legal l h with e|e|e|e|e <;> subst l
  · rfl
  · exact from_first d2 L T t p q r s
  · exact from_second d2 L T t p q r s
  · rw [from_both d2 L T t,from_first d2 L T t]
  rw [from_stored d2 L T t,from_both d2 L T t,from_first d2 L T t]

theorem cross (l m : Flags) (u : valid l) (v : valid m) (h : l ≠ m) :
    entry L T p q l m r s = 0 := by
  by_cases g : l.1 ≠ m.1 ∨ l.2.1 ≠ m.2.1
  · exact hidden d2 L T t _ _ _ _ g r s
  have w : (l=both ∧ m=stored) ∨ (l=stored ∧ m=both) := by
    rcases legal l u with e|e|e|e|e <;> rcases legal m v with f|f|f|f|f <;>
      simp [e,f,Offset.start,onlyA,onlyB,both,stored] at g h ⊢
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact write_zero d2 L T t p q r s
  exact write_zero_rev d2 L T t p q r s

theorem structure_sharp (l m : Flags) :
    entry L T p q l m r s =
      if p=q ∧ l=m ∧ valid l then entry L T p p start start r s else 0 := by
  by_cases u : valid l
  · by_cases v : valid m
    · by_cases g : l=m
      · subst m
        rw [diagonal_cell d2 L T t _ _ _ _ _ u]
        by_cases f : p=q
        · simp [f,u]
        simp [f,initial_cross d2 L T t p q f]
      simp [g,cross d2 L T t p q r s l m u v g]
    have g : l ≠ m := fun h => v (h ▸ u)
    simp [entry,col,invalid _ _ _ m v,show ∀ x : Y → ℂ,
      Apparatus.product (0:Space d X → ℂ) x = 0 from
      fun _ => by funext z;simp [Apparatus.product],g,dot]
  simp [entry,col,invalid _ _ _ l u,Apparatus.product,u,dot]

end ClockNetwork.Universal
