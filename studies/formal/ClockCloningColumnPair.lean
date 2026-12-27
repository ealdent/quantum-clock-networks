import Formal.ClockCloningDoubleProbe

/-!
One successful operator can combine the two shifts with any complex coefficients. Express both central loads in terms of the squared moduli.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}
variable {J : Type} [Fintype J]

namespace Single
open Unique Operational

def x (F : Unit → Matrix3 d) (a : ℝ) (b : Bool) := Complex.normSq (c F a b)
def total (F : Unit → Matrix3 d) (a : ℝ) := ∑ s, power F a s

variable {F : Unit → Matrix3 d}

theorem collapse (b : Bool) :
    power F a (shiftAt d b) = x F a b := by
  rw [power,Fintype.sum_unique]
  rfl

theorem both_shifts (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) :
    total F a = x F a false + x F a true := by
  rw [total,two_term (distinct_iff.mpr v) _ (fun _ => dark h e),collapse,collapse]

theorem middle (h : 0 ≤ a) (e : Line F a) (v : center d ≠ upper d) :
    column (F ()) (upper d) = total F a * width d a - x F a true * tie d a ∧
    column (F ()) (center d) = total F a * width d a - x F a false * tie d a := by
  have y := combined h e
  have z := imbalance h e v
  rw [collapse,collapse,← tie] at z
  have k := even_width (a:=a) v
  have t := both_shifts h e v
  change _ = total F a * _ at y
  simp only [load,Fintype.sum_unique] at y z
  constructor
  · linear_combination y / 2 - z / 2 + total F a * k / 2 - tie d a * t / 2
  linear_combination y / 2 + z / 2 + total F a * k / 2 - tie d a * t / 2

end Single

end ClockNetwork.Cloning
