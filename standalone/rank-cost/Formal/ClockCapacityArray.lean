import Formal.ClockCapacityCoins

/-!
Reinsert all six heights and the five rational entries in the
index order of the spectrum. Reconstruct the exact shape.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped
structure Choice (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  e : Fin n
  b0 : Pack n 3
  b1 : Pack n 3
  b2 : Pack n 5
  b3 : Pack n 5
  b4 : Pack n 4
  b5 : Pack n 3

namespace Choice
variable {n : ℕ} (c : Choice n)
def array : Store n :=
  ![c.a,insertHeight c.b1 0,insertHeight c.b2 0,insertHeight c.b3 0,
    insertHeight c.b4 0,insertHeight c.b5 0,insertHeight c.b0 0,c.b,
    insertHeight c.b2 1,insertHeight c.b3 1,insertHeight c.b4 1,insertHeight c.b5 1,
    c.c,insertHeight c.b2 2,insertHeight c.b3 2,insertHeight c.b0 1,
    c.d,insertHeight c.b1 1,insertHeight c.b2 3,insertHeight c.b3 3,
    insertHeight c.b4 2,c.e,insertHeight c.b0 2,insertHeight c.b1 2,
    insertHeight c.b2 4,insertHeight c.b3 4,insertHeight c.b4 3,insertHeight c.b5 2]

theorem get0 : group c.array row0 = c.b0 := by
  have e : (fun i => c.array (row0 i)) = coordinates n 3 c.b0 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 3).symm_apply_eq).mpr e

theorem get1 : group c.array row1 = c.b1 := by
  have e : (fun i => c.array (row1 i)) = coordinates n 3 c.b1 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 3).symm_apply_eq).mpr e

theorem get2 : group c.array row2 = c.b2 := by
  have e : (fun i => c.array (row2 i)) = coordinates n 5 c.b2 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 5).symm_apply_eq).mpr e

theorem get3 : group c.array row3 = c.b3 := by
  have e : (fun i => c.array (row3 i)) = coordinates n 5 c.b3 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 5).symm_apply_eq).mpr e

theorem get4 : group c.array row4 = c.b4 := by
  have e : (fun i => c.array (row4 i)) = coordinates n 4 c.b4 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 4).symm_apply_eq).mpr e

theorem get5 : group c.array row5 = c.b5 := by
  have e : (fun i => c.array (row5 i)) = coordinates n 3 c.b5 := by
    funext i
    fin_cases i <;> rfl
  exact ((coordinates n 3).symm_apply_eq).mpr e

theorem form : shape c.array =
    (c.b0.1,c.b1.1,c.b2.1,c.b3.1,c.b4.1,c.b5.1) := by
  rw [shape,get0,get1,get2,get3,get4,get5]
end Choice

end ClockNetwork.Capacity
