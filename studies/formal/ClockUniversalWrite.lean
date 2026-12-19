import Formal.ClockUniversalRows

/-!
The two words with both dials active differ only in
the comparison flag. Test the adjacent arm against the
written word to force both cross terms to vanish.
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

theorem write_zero :
    entry L T p q both stored r s = 0 := by
  have e := match_edges L T p q onlyA stored r s t
    (by simp [valid,onlyA]) (by simp [valid,stored])
    (hidden d2 L T t p q onlyA stored (by decide))
  rw [row_first,row_stored] at e
  simp only [hidden d2 L T t p q onlyA stored (by decide) r s,
    hidden d2 L T t p q Offset.start stored (by decide) r s,
    hidden d2 L T t p q onlyA both (by decide) r s] at e
  linear_combination -e

theorem write_zero_rev :
    entry L T p q stored both r s = 0 := by
  have e := match_edges L T p q stored onlyA r s t
    (by simp [valid,stored]) (by simp [valid,onlyA])
    (hidden d2 L T t p q stored onlyA (by decide))
  rw [row_stored,row_first] at e
  simp only [hidden d2 L T t p q stored onlyA (by decide) r s,
    hidden d2 L T t p q both onlyA (by decide) r s,
    hidden d2 L T t p q stored Offset.start (by decide) r s] at e
  linear_combination e

end ClockNetwork.Universal
