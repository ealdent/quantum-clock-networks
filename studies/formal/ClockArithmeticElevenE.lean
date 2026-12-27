import Formal.ClockArithmeticPower

/-!
The orbit of a root of f4 in characteristic 11.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]
local instance primeElevenE : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (x : R) (e : poly x 4 = 0)
include e

theorem power11_4_1 : power 11 x 1 = x^3 + 5*x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [single]
  linear_combination (x^7 - 5*x^5 + 2*x^3 - 5*x) * m +
    (x^10 - 3*x^9 - x^8 + 16*x^7 - 18*x^6 - x^5 + 3*x^4 + 15*x^3 - 20*x^2 + 5*x) * z

theorem power11_4_2 : power 11 x 2 = x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 1,power11_4_1 x e]
  simp only [map_pow,map_mul,map_add,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_4_1 x e]
  linear_combination (x^5 - x^3 + 2*x) * m +
    (x^8 - 2*x^7 + 3*x^6 + 9*x^5 - 2*x^4 + 6*x^3 + 8*x^2) * z

end ClockNetwork.Arithmetic
