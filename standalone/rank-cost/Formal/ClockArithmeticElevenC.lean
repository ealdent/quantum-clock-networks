import Formal.ClockArithmeticPower

/-!
The orbit of a root of f2 in characteristic 11.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]
local instance primeElevenC : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (x : R) (e : poly x 2 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power11_2_1 : power 11 x 1 = -3*x^4 - 5*x^3 - x^2 + 2*x := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [single]
  linear_combination (x^6 + x^5 + 5*x^4 + 2*x^3 - 5*x^2 + 3*x + 1) * m +
    (x^10 - 4*x^9 + 9*x^8 - 18*x^7 + 22*x^6 + 15*x^5 - 61*x^4 + 52*x^3 - 14*x^2 - 3*x + 1) * z

set_option maxHeartbeats 1200000 in
theorem power11_2_2 : power 11 x 2 = x := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 1,power11_2_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_2_1 x e]
  linear_combination (-x^11 - 4*x^10 - 4*x^9 + 4*x^8 + 5*x^7 + 5*x^6 - 5*x^5 - 5*x^4 - 5*x^3 + 3*x^2 - 5*x + 4) * m +
    (-22*x^16 - 148*x^15 - 397*x^14 - 492*x^13 - 129*x^12 + 401*x^11 + 516*x^10 + 41*x^9 - 180*x^8 - 166*x^7 + 43*x^6 - 4*x^5 + 79*x^4 - 87*x^3 + 65*x^2 - 28*x + 4) * z

end ClockNetwork.Arithmetic
