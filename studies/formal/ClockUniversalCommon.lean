import Formal.ClockUniversalInitial

/-!
The additional two superposition settings force the
compressed observable to be the identity on all legal cell
labels tensored with a single reference block.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (c : Coherent L T)
variable (p q : Choice d) (l m : Flags) (r s : Y → ℂ)

def block (r s : Y → ℂ) := entry L T (0,0) (0,0) start start r s
include d2 t c
theorem constant_start :
    entry L T p p start start r s = block L T r s := by
  rcases p with ⟨x,y⟩
  exact (same_dial d2 L T t true x y r s c 0).trans
    (same_dial d2 L T t false y 0 r s c 0)

theorem universal :
    entry L T p q l m r s =
    dot (cell L.A L.B p l) (cell L.A L.B q m) * block L T r s := by
  rw [structure_sharp d2 L T t,constant_start d2 L T t c,pair_cell]
  split <;> simp

end ClockNetwork.Universal
