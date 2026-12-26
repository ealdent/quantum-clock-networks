import Formal.ClockOffsetTestVector

/-!
A positive vector on the sixteen shapes of a six-site ring.
Only the entries and their integer residual inequalities
enter the proof. The kernel checks every row.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

open Token Circle
variable {n : ℕ} [NeZero n] [Fact (2 < n)]

local instance : Fact (2 < 6) := ⟨by decide⟩

def sixVector : Tile 6 → ℤ
  | none => 1000000000000000000000
  | some g =>
    match hi g, lo g with
    | 1, _ => 1975639604046001249395
    | 2, _ => 2439395724560520922837
    | 3, 1 => 2600396335834201124071
    | 3, _ => 2682726588062574430495
    | 4, 0 | 4, 3 => 2813708152786920956951
    | 4, _ => 2729723604918757000628
    | 5, 0 | 5, 4 => 2883962624229689504310
    | 5, 2 => 2763382146549839547537
    | _, _ => 2805892201367615128376

def testRow (p : Tile 6) :=
  0 < sixVector p ∧
    24360395953998750 * sixVector p ≤ 10^18 * pinnedStep sixVector p ∧
    10^18 * pinnedStep sixVector p ≤ 24360395953998751 * sixVector p

set_option maxHeartbeats 1500000 in
theorem six_rows : ∀ p : Tile 6, testRow p := by
  unfold testRow
  decide

end ClockNetwork.Offset
