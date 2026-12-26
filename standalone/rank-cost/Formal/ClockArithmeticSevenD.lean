import Formal.ClockArithmeticPower

/-!
The orbit of a root of f3 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenD : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 3 = 0)
include e

theorem power7_3_1 : power 7 x 1 = -x^4 - x^3 + 3*x + 2 := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^2 - x - 3) * m +
    (2*x^6 - 10*x^5 + 20*x^4 - 4*x^3 - 35*x^2 + 36*x - 8) * z

set_option maxHeartbeats 1200000 in
theorem power7_3_2 : power 7 x 2 = -x^4 + 3*x^3 - 3*x := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 1,power7_3_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_3_1 x e]
  linear_combination (-x^11 - 3*x^10 + x^9 - x^8 + 2*x^7 - 3*x^6 - 3*x^5 - 2*x^4 - 2*x^3 + 2*x^2 + 2*x - 3) * m +
    (-2*x^15 + 2*x^14 + 12*x^13 - 42*x^12 + 75*x^11 - 62*x^10 + 44*x^9 - 92*x^8 + 2*x^7 + 64*x^6 + 32*x^5 + 52*x^4 - x^3 - 110*x^2 + 27*x - 10) * z

set_option maxHeartbeats 1200000 in
theorem power7_3_3 : power 7 x 3 = x^4 - 2*x^3 + 3*x^2 + 2*x + 2 := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 2,power7_3_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_3_1 x e]
  linear_combination (-x^11 - 3*x^10 + x^9 - x^8 - 2*x^7 + 3*x^6 + 2*x^5 - 2*x^4 - 2*x^3 + 2*x^2 - 2*x) * m +
    (-2*x^15 + 2*x^14 + 12*x^13 - 42*x^12 + 65*x^11 - 19*x^10 - 61*x^9 + 32*x^8 + 10*x^7 + 3*x^6 + x^5 + 65*x^4 - 84*x^3 + 23*x^2 - 5*x) * z

set_option maxHeartbeats 1200000 in
theorem power7_3_4 : power 7 x 4 = x := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 3,power7_3_3 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_3_1 x e]
  linear_combination (x^11 + 3*x^10 - x^9 + x^8 + x^7 + 2*x^6 + x^5 + 2*x^4 - 2*x^3 + x^2 + 3*x - 1) * m +
    (2*x^15 - 2*x^14 - 12*x^13 + 42*x^12 - 68*x^11 + 36*x^10 + 8*x^9 + 44*x^8 - 31*x^7 + 8*x^6 - 96*x^5 + 16*x^4 + 61*x^3 - 34*x^2 + 30*x) * z

end ClockNetwork.Arithmetic
