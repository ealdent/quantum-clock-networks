import Formal.ClockArithmeticPower

/-!
The orbit of a root of f5 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenF : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 5 = 0)
include e

theorem power7_5_1 : power 7 x 1 = 3 - x := by
  have m : x^3 - 8*x^2 + 13*x - 4 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^4 + x^3 + 2*x^2 - 1) * m +
    (x^6 - x^5 + x^4 - 3*x^3 + 2*x - 1) * z

theorem power7_5_2 : power 7 x 2 = x := by
  rw [advance 7 x 1,power7_5_1 x e]
  simp only [map_sub,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_5_1 x e]
  ring

end ClockNetwork.Arithmetic
