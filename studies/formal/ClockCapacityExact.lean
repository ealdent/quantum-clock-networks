import Formal.ClockCapacityFill

/-!
The earlier count is exact for this compressed reference at every
nonzero coupling. Count the distinct real energies without rounding.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped

theorem cardinal (n : ℕ) {a : ℝ} (h : a ≠ 0) :
    Fintype.card (Bin n a) = Compressed.limit n := by
  apply le_antisymm (smaller n a)
  rw [← ledger_size]
  let choose := Function.surjInv (all_labels n)
  apply Fintype.card_le_of_injective (tag n a ∘ choose)
  intro u v e
  have m : Compressed.price n a (choose u) = Compressed.price n a (choose v) :=
    congrArg Subtype.val e
  have b := necessary _ _ h m
  rw [show record (choose u) = u from Function.surjInv_eq (all_labels n) u,
      show record (choose v) = v from Function.surjInv_eq (all_labels n) v] at b
  exact b

theorem zero_price (n : ℕ) [NeZero n] : Fintype.card (Bin n 0) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let u : Store n := fun _ => 0
  refine ⟨tag n 0 u,?_⟩
  intro i
  obtain ⟨v,rfl⟩ := Compressed.onto n 0 i
  apply Subtype.ext
  change Compressed.price n 0 v = Compressed.price n 0 u
  simp [Compressed.price_eq]

theorem guessing_size {a : ℝ} (h : a ≠ 0) :
    2^170 < Fintype.card (Bin 393 a) ∧ Fintype.card (Bin 393 a) ≤ 2^171 := by
  rw [cardinal _ h]
  norm_num [Compressed.limit,ways]

theorem binary_size {a : ℝ} (h : a ≠ 0) :
    2^159 < Fintype.card (Bin 263 a) ∧ Fintype.card (Bin 263 a) ≤ 2^160 := by
  rw [cardinal _ h]
  norm_num [Compressed.limit,ways]

end ClockNetwork.Capacity
