import Formal.ClockCompressedLabels

/-!
Group the 23 nonlinear entries by their irreducible candidates.
Remove the minimum of each tuple, without rounding the real energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped
def row0 : Fin 3 → Fin 28 := ![6,15,22]
def row1 : Fin 3 → Fin 28 := ![1,17,23]
def row2 : Fin 5 → Fin 28 := ![2,8,13,18,24]
def row3 : Fin 5 → Fin 28 := ![3,9,14,19,25]
def row4 : Fin 4 → Fin 28 := ![4,10,20,26]
def row5 : Fin 3 → Fin 28 := ![5,11,27]

variable {n k : ℕ} [NeZero k] (y : Store n)
def group (f : Fin k → Fin 28) : Pack n k :=
  (coordinates n k).symm (fun i => y (f i))
def level (f : Fin k → Fin 28) : ℤ := (group y f).2.val
def remnant (f : Fin k → Fin 28) (i : Fin k) : ℤ := ((group y f).1.val i).val

theorem entry (f : Fin k → Fin 28) (i : Fin k) :
    slot y (f i) = remnant y f i + level y f := by
  have h := congrFun ((coordinates n k).apply_symm_apply (fun j => y (f j))) i
  have z := congrArg Fin.val h
  unfold slot remnant level
  rw [← Int.natCast_add]
  exact congrArg Int.ofNat z.symm

theorem room (f : Fin k → Fin 28) :
    0 ≤ level y f ∧ level y f ≤ (widthOf (group y f).1:ℤ) := by
  have t := (group y f).2.isLt
  unfold level
  omega

def shape : Forms n :=
  ⟨(group y row0).1,
   (group y row1).1,
   (group y row2).1,
   (group y row3).1,
   (group y row4).1,
   (group y row5).1⟩

def floorOf (x : Forms n) : ℤ :=
  -9*(↑(n-1):ℤ) + ((x.1.val 2).val:ℤ) + ((x.2.1.val 2).val:ℤ) -
    ((x.2.2.1.val 4).val:ℤ) + ((x.2.2.2.1.val 4).val:ℤ) +
    2*((x.2.2.2.2.1.val 3).val:ℤ) + ((x.2.2.2.2.2.val 2).val:ℤ) -
    (widthOf x.2.2.1:ℤ)

end ClockNetwork.Compressed
