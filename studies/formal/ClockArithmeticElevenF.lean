import Formal.ClockArithmeticPower

/-!
The orbit of a root of f5 in characteristic 11.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]
local instance primeElevenF : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (x : R) (e : poly x 5 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power11_5_1 : power 11 x 1 = 3*x^2 + 4*x - 2 := by
  have m : x^3 - 8*x^2 + 13*x - 4 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [single]
  linear_combination (x^8 - 3*x^7 - 4*x^6 - 4*x^4 - 4*x^3 - 2*x^2 - 2*x + 5) * m +
    (x^10 - 3*x^9 + x^8 + 4*x^7 - 4*x^6 + 2*x^5 + 2*x^4 - x^3 + 5*x^2 - 7*x + 2) * z

theorem power11_5_2 : power 11 x 2 = -3*x^2 - 5*x - 1 := by
  have m : x^3 - 8*x^2 + 13*x - 4 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 1,power11_5_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_5_1 x e]
  linear_combination (5*x + 2) * m +
    (2*x^4 + 10*x^3 - 2*x^2 - 3*x + 1) * z

theorem power11_5_3 : power 11 x 3 = x := by
  have m : x^3 - 8*x^2 + 13*x - 4 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 2,power11_5_2 x e]
  simp only [map_pow,map_mul,map_sub,map_neg,map_one,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_5_1 x e]
  linear_combination (-5*x - 2) * m +
    (-2*x^4 - 10*x^3 + 2*x^2 + 3*x - 1) * z

end ClockNetwork.Arithmetic
