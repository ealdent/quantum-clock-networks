import Formal.ClockArithmeticPower

/-!
The orbit of a root of f3 in characteristic 11.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 11]
local instance primeElevenD : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (x : R) (e : poly x 3 = 0)
include e

theorem power11_3_1 : power 11 x 1 = -x^4 + 3*x^3 + x^2 - 3*x - 4 := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [single]
  linear_combination (x^6 + 2*x^5 - x^4 - 4*x^3 - x^2 + 1) * m +
    (x^10 - 3*x^9 - x^8 + 14*x^7 - 5*x^6 - 26*x^5 + 22*x^4 - 4*x^3 + 9*x^2 - 8*x + 2) * z

set_option maxHeartbeats 1200000 in
theorem power11_3_2 : power 11 x 2 = -5*x^4 + 4*x^3 + 2*x^2 + 4*x - 2 := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 1,power11_3_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_3_1 x e]
  linear_combination (-x^11 - x^10 - 3*x^9 - 4*x^8 + 2*x^7 + 5*x^6 + 2*x^5 + 3*x^4 + 4*x^3 - 3*x^2 + 5*x - 1) * m +
    (-3*x^13 + 19*x^12 - 19*x^11 - 66*x^10 + 79*x^9 + 121*x^8 - 88*x^7 - 199*x^6 + 35*x^5 + 118*x^4 + 221*x^3 - 129*x^2 - 90*x - 40) * z

set_option maxHeartbeats 1200000 in
theorem power11_3_3 : power 11 x 3 = -5*x^4 + 3*x^3 + 5*x := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 2,power11_3_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_3_1 x e]
  linear_combination (-5*x^11 - 5*x^10 - 4*x^9 + 2*x^8 - x^7 + 3*x^6 - x^5 + 4*x^4 - 5*x^3 - 3*x^2 - x - 1) * m +
    (-x^14 - 4*x^13 + 63*x^12 - 117*x^11 - 126*x^10 + 221*x^9 + 479*x^8 - 381*x^7 - 743*x^6 - 48*x^5 + 870*x^4 + 490*x^3 - 305*x^2 - 392*x - 140) * z

set_option maxHeartbeats 1200000 in
theorem power11_3_4 : power 11 x 4 = x^3 - 3*x^2 + 4*x - 3 := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 3,power11_3_3 x e]
  simp only [map_pow,map_mul,map_add,map_neg,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_3_1 x e]
  linear_combination (-5*x^11 - 5*x^10 - 4*x^9 + 2*x^8 - 4*x^6 + 4*x^5 + 2*x^4 + 4*x^3 - x^2 - 5*x - 1) * m +
    (-x^14 - 4*x^13 + 63*x^12 - 116*x^11 - 138*x^10 + 276*x^9 + 359*x^8 - 247*x^7 - 850*x^6 + 62*x^5 + 820*x^4 + 434*x^3 - 263*x^2 - 390*x - 137) * z

set_option maxHeartbeats 1200000 in
theorem power11_3_5 : power 11 x 5 = x := by
  have m : x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18 = 0 := e
  have z : (11 : R) = 0 := CharP.cast_eq_zero R 11
  rw [advance 11 x 4,power11_3_4 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 11 x,power11_3_1 x e]
  linear_combination (-x^7 - 4*x^6 - 5*x^5 + 2*x^4 - 3*x^3 - 4*x^2 + x + 3) * m +
    (-x^10 + 5*x^9 + x^8 - 33*x^7 + 51*x^6 - 44*x^5 + 2*x^4 + 49*x^3 + 12*x^2 - 44*x - 7) * z

end ClockNetwork.Arithmetic
