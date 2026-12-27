import Formal.ClockCompressedRows

/-!
Bound the doubled rational contribution conditional on all six shapes.
Its lower end uses the negative coefficient in the first quintic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped
variable {n : ℕ} (y : Store n)
def coins := slot y 16 + 3*slot y 21 - (5*slot y 0 + 3*slot y 7 + slot y 12)

theorem coin_interval :
    -9*(↑(n-1):ℤ) ≤ coins y ∧ coins y ≤ 4*(↑(n-1):ℤ) := by
  unfold coins
  constructor <;> linarith only [width y 0,width y 7,width y 12,width y 16,width y 21]

def extra := units y - floorOf (shape y)

theorem separate :
    extra y = coins y + 9*(↑(n-1):ℤ) +
      level y row0 + level y row1 + ((widthOf (shape y).2.2.1:ℤ) - level y row2) +
      level y row3 + 2*level y row4 + level y row5 := by
  have e0 : slot y 22 = ((shape y).1.val 2).val + level y row0 := entry y row0 2
  have e1 : slot y 23 = ((shape y).2.1.val 2).val + level y row1 := entry y row1 2
  have e2 : slot y 24 = ((shape y).2.2.1.val 4).val + level y row2 := entry y row2 4
  have e3 : slot y 25 = ((shape y).2.2.2.1.val 4).val + level y row3 := entry y row3 4
  have e4 : slot y 26 = ((shape y).2.2.2.2.1.val 3).val + level y row4 := entry y row4 3
  have e5 : slot y 27 = ((shape y).2.2.2.2.2.val 2).val + level y row5 := entry y row5 2
  unfold extra units balance floorOf coins
  rw [e0,e1,e2,e3,e4,e5]
  ring

theorem span : 0 ≤ extra y ∧ extra y ≤ (space (shape y):ℤ) := by
  rw [separate]
  unfold space shape
  push_cast
  constructor <;> linarith only [coin_interval y,room y row0,room y row1,room y row2,
    room y row3,room y row4,room y row5]

def record : Ledger n := ⟨shape y,⟨(extra y).toNat,by have := span y;omega⟩⟩
theorem recover_units : units y = floorOf (record y).1 + ((record y).2.val:ℤ) := by
  change units y = floorOf (shape y) + ((extra y).toNat:ℤ)
  rw [Int.toNat_of_nonneg (span y).1,extra]
  ring

end ClockNetwork.Compressed
