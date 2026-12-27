import Formal.ClockUniversalWrite

/-!
Following the four edges of a spanning tree forces
the same detector block on each legal clock word, even
for different source labels on its two sides.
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

theorem from_first :
    entry L T p q onlyA onlyA r s =
      entry L T p q Offset.start Offset.start r s := by
  have e := match_edges L T p q Offset.start onlyA r s t
    (by simp [valid,Offset.start]) (by simp [valid,onlyA])
    (hidden d2 L T t p q Offset.start onlyA (by decide))
  rw [row_zero,row_first] at e
  simp only [hidden d2 L T t p q Offset.start onlyA (by decide) r s,
    hidden d2 L T t p q onlyB onlyA (by decide) r s,
    hidden d2 L T t p q Offset.start both (by decide) r s] at e
  linear_combination -e

theorem from_second :
    entry L T p q onlyB onlyB r s =
      entry L T p q Offset.start Offset.start r s := by
  have e := match_edges L T p q Offset.start onlyB r s t
    (by simp [valid,Offset.start]) (by simp [valid,onlyB])
    (hidden d2 L T t p q Offset.start onlyB (by decide))
  rw [row_zero,row_second] at e
  simp only [hidden d2 L T t p q Offset.start onlyB (by decide) r s,
    hidden d2 L T t p q onlyA onlyB (by decide) r s,
    hidden d2 L T t p q Offset.start both (by decide) r s] at e
  linear_combination -e

theorem from_both :
    entry L T p q both both r s =
      entry L T p q onlyA onlyA r s := by
  have e := match_edges L T p q onlyA both r s t
    (by simp [valid,onlyA]) (by simp [valid,both])
    (hidden d2 L T t p q onlyA both (by decide))
  rw [row_first,row_join] at e
  simp only [hidden d2 L T t p q onlyA both (by decide) r s,
    hidden d2 L T t p q Offset.start both (by decide) r s,
    hidden d2 L T t p q onlyA onlyB (by decide) r s,
    hidden d2 L T t p q onlyA stored (by decide) r s] at e
  linear_combination -e

theorem from_stored :
    entry L T p q stored stored r s =
      entry L T p q both both r s := by
  have e := match_edges L T p q both stored r s t
    (by simp [valid,both]) (by simp [valid,stored])
    (write_zero d2 L T t p q)
  rw [row_join,row_stored,write_zero d2 L T t p q r s] at e
  simp only [hidden d2 L T t p q onlyB stored (by decide) r s,
    hidden d2 L T t p q onlyA stored (by decide) r s] at e
  linear_combination -e

end ClockNetwork.Universal
