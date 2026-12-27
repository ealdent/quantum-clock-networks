import Formal.ClockArithmeticPower

/-!
The orbit of a root of f1 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenB : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 1 = 0)
include e

theorem power7_1_1 : power 7 x 1 = 3*x^2 - x - 1 := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^4 + x^3 - x^2 - x + 3) * m +
    (x^6 - x^5 - 3*x^4 + x^3 + 5*x^2 - 7*x + 1) * z

theorem power7_1_2 : power 7 x 2 = x := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 1,power7_1_1 x e]
  simp only [map_pow,map_mul,map_sub,map_one,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_1_1 x e]
  linear_combination (2 - x) * m +
    (4*x^4 - 4*x^3 + 2*x^2 - 4*x + 1) * z

end ClockNetwork.Arithmetic
