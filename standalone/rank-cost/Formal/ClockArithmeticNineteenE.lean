import Formal.ClockArithmeticPower

/-!
The orbit of a root of f4 in characteristic 19.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 19]
local instance primeNineteenE : Fact (Nat.Prime 19) := ⟨by decide⟩
variable (x : R) (e : poly x 4 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power19_4_1 : power 19 x 1 = 6*x^3 - 8*x^2 + 5*x + 3 := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [single]
  linear_combination (x^15 - 8*x^14 + 7*x^13 + 7*x^12 - 2*x^11 + 2*x^10 - x^9 + 7*x^8 - x^7 - 3*x^6 + 2*x^5 + 8*x^4 + 6*x^3 + 5*x - 5) * m +
    (x^18 - 7*x^17 + 22*x^16 - 29*x^15 + 6*x^14 + 17*x^13 - 14*x^12 + 12*x^11 - 18*x^10 + 17*x^9 - 6*x^7 - 6*x^6 + 5*x^5 + 12*x^4 - 17*x^3 + 22*x^2 - 15*x + 3) * z

set_option maxHeartbeats 1200000 in
theorem power19_4_2 : power 19 x 2 = x := by
  have m : x^4 - 11*x^3 + 38*x^2 - 44*x + 12 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 1,power19_4_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_4_1 x e]
  linear_combination (4*x^5 + 9*x^4 - 9*x^3 - 4*x^2 - 3*x + 9) * m +
    (68*x^9 - 271*x^8 + 532*x^7 - 543*x^6 + 247*x^5 + 90*x^4 - 109*x^3 - 12*x^2 + 54*x) * z

end ClockNetwork.Arithmetic
