import Formal.ClockArithmeticPower

/-!
The orbit of a root of f2 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenC : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 2 = 0)
include e

theorem power7_2_1 : power 7 x 1 = x^4 + x^2 - 3*x + 1 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^2 - 2*x + 2) * m +
    (2*x^6 - 11*x^5 + 31*x^4 - 50*x^3 + 46*x^2 - 21*x + 3) * z

set_option maxHeartbeats 1200000 in
theorem power7_2_2 : power 7 x 2 = 2*x^4 - 3*x^3 - 2*x^2 + 3*x - 1 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 1,power7_2_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_one,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_2_1 x e]
  linear_combination (x^11 - 2*x^10 - x^9 + 2*x^8 - 2*x^7 - 3*x^6 - 2*x^5 - x^3 - x^2 - x - 2) * m +
    (2*x^15 - 10*x^14 + 24*x^13 - 23*x^12 - 16*x^11 + 52*x^10 - 38*x^9 + 15*x^8 - 31*x^7 + 45*x^6 - 37*x^5 + 28*x^4 - 12*x^3 - 9*x^2 + 15*x - 3) * z

set_option maxHeartbeats 1200000 in
theorem power7_2_3 : power 7 x 3 = -x^3 - 3*x^2 + 1 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 2,power7_2_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_one,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_2_1 x e]
  linear_combination (2*x^11 + 3*x^10 - 2*x^9 - 3*x^8 + 2*x^5 + x^3 - x^2 + 3*x - 3) * m +
    (3*x^15 - 8*x^14 - 2*x^13 + 33*x^12 - 39*x^11 + 2*x^10 + 11*x^9 + 14*x^8 - 19*x^7 + 8*x^6 - 9*x^5 - 7*x^4 + 52*x^3 - 67*x^2 + 33*x - 5) * z

set_option maxHeartbeats 1200000 in
theorem power7_2_4 : power 7 x 4 = x := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 3,power7_2_3 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_one,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_2_1 x e]
  linear_combination (-x^7 + 2*x^6 + 2*x^5 - 3*x^3 - x^2 + 2*x - 1) * m +
    (-2*x^11 + 10*x^10 - 23*x^9 + 20*x^8 + 4*x^7 - x^6 - 19*x^5 - 8*x^4 + 47*x^3 - 42*x^2 + 16*x - 2) * z

end ClockNetwork.Arithmetic
