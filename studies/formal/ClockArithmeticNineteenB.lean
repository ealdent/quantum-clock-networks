import Formal.ClockArithmeticPower

/-!
The orbit of a root of f1 in characteristic 19.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 19]
local instance primeNineteenB : Fact (Nat.Prime 19) := ⟨by decide⟩
variable (x : R) (e : poly x 1 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power19_1_1 : power 19 x 1 = 6*x^2 + 3*x - 6 := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [single]
  linear_combination (x^16 + 8*x^15 - 9*x^14 - 8*x^13 + x^12 + 4*x^11 - 5*x^9 + 6*x^8 - 5*x^7 + 6*x^6 + 7*x^5 + 7*x^4 - 6*x^3 + 6*x^2 + 6*x - 3) * m +
    (3*x^17 - 10*x^16 + 5*x^15 + 6*x^14 - 3*x^12 - 2*x^11 + 7*x^10 - 8*x^9 + 7*x^8 - 3*x^7 - 2*x^6 - 8*x^5 + 8*x^4 - 3*x^3 - 6*x^2 + 3*x) * z

theorem power19_1_2 : power 19 x 2 = -6*x^2 - 4*x - 5 := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 1,power19_1_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_1_1 x e]
  linear_combination (7*x + 6) * m +
    (11*x^4 + 14*x^3 - 22*x^2 - 15*x + 11) * z

theorem power19_1_3 : power 19 x 3 = x := by
  have m : x^3 - 8*x^2 + 16*x - 2 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 2,power19_1_2 x e]
  simp only [map_pow,map_mul,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_1_1 x e]
  linear_combination (-7*x - 6) * m +
    (-11*x^4 - 14*x^3 + 22*x^2 + 15*x - 11) * z

end ClockNetwork.Arithmetic
