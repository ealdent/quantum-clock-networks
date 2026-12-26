import Formal.ClockArithmeticPower

/-!
The orbit of a root of f0 in characteristic 7.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 7]
local instance primeSevenA : Fact (Nat.Prime 7) := ⟨by decide⟩
variable (x : R) (e : poly x 0 = 0)
include e

theorem power7_0_1 : power 7 x 1 = -3*x^2 - 2 := by
  have m : x^3 - 8*x^2 + 18*x - 10 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [single]
  linear_combination (x^4 + x^3 - 3*x^2 + 3*x - 3) * m +
    (x^6 - x^5 - 5*x^4 + 13*x^3 - 15*x^2 + 12*x - 4) * z

theorem power7_0_2 : power 7 x 2 = 3*x^2 - x + 3 := by
  have m : x^3 - 8*x^2 + 18*x - 10 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 1,power7_0_1 x e]
  simp only [map_pow,map_mul,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_0_1 x e]
  linear_combination (x + 1) * m +
    (-4*x^4 + x^3 - 7*x^2 - x - 1) * z

theorem power7_0_3 : power 7 x 3 = x := by
  have m : x^3 - 8*x^2 + 18*x - 10 = 0 := e
  have z : (7 : R) = 0 := CharP.cast_eq_zero R 7
  rw [advance 7 x 2,power7_0_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 7 x,power7_0_1 x e]
  linear_combination (-x - 1) * m +
    (4*x^4 - x^3 + 7*x^2 + x + 1) * z

end ClockNetwork.Arithmetic
