import Formal.ClockUniversalMoves

/-!
On a valid cell, one propagation edge contributes
the ordinary difference of its endpoints with the sign
specified by the occupied word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (A B : Family (ZMod d) X) (p : Choice d)
theorem routes :
    first A p.1 (answer A B p start) = answer A B p onlyA ∧
    second B p.2 (answer A B p start) = answer A B p onlyB ∧
    first A p.1 (answer A B p onlyB) = answer A B p both ∧
    second B p.2 (answer A B p onlyA) = answer A B p both ∧
    Offset.write (offsets A B) (answer A B p both) = answer A B p stored := by
  have h := answer_zero A B p
  exact ⟨(sub_eq_zero.mp (h .aFirst)).symm,(sub_eq_zero.mp (h .bFirst)).symm,
    (sub_eq_zero.mp (h .aSecond)).symm,(sub_eq_zero.mp (h .bSecond)).symm,
    (sub_eq_zero.mp (h .compare)).symm⟩

def difference {D : Type} [Zero D] [Sub D] [Add D] (f : Flags → D) (l x y : Flags) :=
  (if y=l then f y - f x else 0) + (if x=l then f x - f y else 0)

variable (l : Flags) (v : Space d X → ℂ)
theorem edge (x y : Flags) (g : x ≠ y) (U : Operator (Device d X)) (h : Exact U)
    (e : U (answer A B p x) = answer A B p y) :
    dot (row (cell A B p l) p y - U (row (cell A B p l) p x))
        (row v p y - U (row v p x)) =
      difference (fun m => dot (cell A B p m) v) l x y := by
  simp only [cell_row,eq_self,true_and,difference,pick_cell]
  by_cases a : y=l
  · subst l
    rw [if_pos rfl,if_neg g,if_neg g,if_pos rfl,map_zero,sub_zero,add_zero]
    exact receive U h _ _ _ _ e.symm
  rw [if_neg a,if_neg a,zero_add,zero_sub]
  split
  next b =>
    subst l
    exact send U h _ _ _ _ e.symm
  simp [dot]

end ClockNetwork.Universal
