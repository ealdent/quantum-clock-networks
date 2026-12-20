import Formal.ClockArithmeticPower

/-!
The orbit of a root of f1 in characteristic 11.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]
local instance primeElevenB : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (x : R) (e : poly x 1 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power11_1_1 : power 11 x 1 = -2*x^2 + 3*x + 5 := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [single]
  linear_combination (x^8 - 3*x^7 + 4*x^6 + 5*x^5 + 3*x^4 - 4*x^3 - 4*x^2 + 5*x - 3) * m +
    (x^10 - 4*x^9 + 7*x^8 - 3*x^7 - 4*x^6 - 6*x^5 + 3*x^4 + 9*x^3 - 10*x^2 + 5*x - 1) * z

theorem power11_1_2 : power 11 x 2 = x := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 1,power11_1_1 x e]
  simp only [map_pow,map_mul,map_add,map_neg,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_1_1 x e]
  linear_combination (3*x + 4) * m +
    (-x^4 + 4*x^3 - 10*x - 2) * z

end ClockNetwork.Arithmetic
