import Formal.ClockArithmeticPower

/-!
The orbit of a root of f4 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenE : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 4 = 0)
include e

theorem power7_4_1 : power 7 x 1 = -x^3 - x^2 - 2*x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^3 - 3*x^2 - x) * m +
    (2*x^6 - 10*x^5 + 21*x^4 - 15*x^3 - x^2 + 2*x) * z

theorem power7_4_2 : power 7 x 2 = 3*x^3 + x^2 - 3*x - 3 := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 1,power7_4_1 x e]
  simp only [map_pow,map_mul,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_4_1 x e]
  linear_combination (x^5 - x^3 + 3*x^2 - 2*x + 2) * m +
    (2*x^8 - 4*x^7 + 6*x^6 + 11*x^5 - 25*x^4 + 35*x^3 - 29*x^2 + 17*x - 3) * z

theorem power7_4_3 : power 7 x 3 = -2*x^3 - 3*x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 2,power7_4_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_4_1 x e]
  linear_combination (-3*x^5 + 3*x^3 + 3*x^2 + x - 2) * m +
    (-6*x^8 + 12*x^7 - 20*x^6 - 14*x^5 + 3*x^3 + 13*x^2 - 13*x + 3) * z

theorem power7_4_4 : power 7 x 4 = x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 3,power7_4_3 x e]
  simp only [map_pow,map_mul,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_4_1 x e]
  linear_combination (2*x^5 - 2*x^3 + x^2 + x) * m +
    (4*x^8 - 8*x^7 + 13*x^6 + 14*x^5 - 13*x^4 + 7*x^3 + 5*x^2 - x) * z

end ClockNetwork.Arithmetic
