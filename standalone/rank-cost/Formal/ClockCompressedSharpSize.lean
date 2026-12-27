import Formal.ClockCompressedRange

/-!
Decode the relevant differences from a pair of positions in the
same tuple. This gives the tighter dimension bound for every bank.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped
variable {n k : ℕ} [NeZero k] (y z : Store n)
theorem same_row (f : Fin k → Fin 28) (get : Forms n → Flat n k)
    (e : shape y = shape z)
    (b : get (shape y) = (group y f).1) (c : get (shape z) = (group z f).1)
    (i j : Fin k) :
    slot y (f i) - slot y (f j) = slot z (f i) - slot z (f j) := by
  have g : (group y f).1 = (group z f).1 := b.symm.trans ((congrArg get e).trans c)
  simp only [entry,remnant,g,add_sub_add_right_eq_sub]

theorem same_digits (e : shape y = shape z) : digit y = digit z := by
  funext j
  fin_cases j
  · exact same_row y z row0 (fun x => x.1) e rfl rfl 0 2
  · exact same_row y z row0 (fun x => x.1) e rfl rfl 1 2
  · exact same_row y z row1 (fun x => x.2.1) e rfl rfl 0 2
  · exact same_row y z row1 (fun x => x.2.1) e rfl rfl 1 2
  · exact same_row y z row2 (fun x => x.2.2.1) e rfl rfl 0 4
  · exact same_row y z row2 (fun x => x.2.2.1) e rfl rfl 1 4
  · exact same_row y z row2 (fun x => x.2.2.1) e rfl rfl 2 4
  · exact same_row y z row2 (fun x => x.2.2.1) e rfl rfl 3 4
  · exact same_row y z row3 (fun x => x.2.2.2.1) e rfl rfl 0 4
  · exact same_row y z row3 (fun x => x.2.2.2.1) e rfl rfl 1 4
  · exact same_row y z row3 (fun x => x.2.2.2.1) e rfl rfl 2 4
  · exact same_row y z row3 (fun x => x.2.2.2.1) e rfl rfl 3 4
  · exact same_row y z row4 (fun x => x.2.2.2.2.1) e rfl rfl 0 3
  · exact same_row y z row4 (fun x => x.2.2.2.2.1) e rfl rfl 1 3
  · exact same_row y z row4 (fun x => x.2.2.2.2.1) e rfl rfl 2 3
  · exact same_row y z row5 (fun x => x.2.2.2.2.2) e rfl rfl 0 2
  · exact same_row y z row5 (fun x => x.2.2.2.2.2) e rfl rfl 1 2

theorem sufficient (a : ℝ) (e : record y = record z) :
    price n a y = price n a z := by
  have g : shape y = shape z := congrArg Sigma.fst e
  rw [exact_energy a y,exact_energy a z,same_digits y z g,recover_units,recover_units z,e]

theorem smaller (n : ℕ) (a : ℝ) : Fintype.card (Bin n a) ≤ limit n := by
  rw [← ledger_size]
  let map := record ∘ Function.surjInv (onto n a)
  apply Fintype.card_le_of_injective map
  intro i j h
  have t (u : Bin n a) : price n a (Function.surjInv (onto n a) u) = u.val :=
    congrArg Subtype.val (Function.surjInv_eq (onto n a) u)
  apply Subtype.ext
  rw [← t i,← t j]
  exact sufficient _ _ a h

end ClockNetwork.Compressed
