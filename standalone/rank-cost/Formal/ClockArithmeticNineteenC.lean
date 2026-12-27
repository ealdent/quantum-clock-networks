import Formal.ClockArithmeticPower

/-!
The orbit of a root of f2 in characteristic 19.
Each identity is an integer polynomial combination of the defining relations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R] [CharP R 19]
local instance primeNineteenC : Fact (Nat.Prime 19) := ⟨by decide⟩
variable (x : R) (e : poly x 2 = 0)
include e

set_option maxHeartbeats 1200000 in
theorem power19_2_1 : power 19 x 1 = 2*x^4 - 2*x^3 + 9*x^2 - x + 4 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [single]
  linear_combination (x^14 - 7*x^13 - 2*x^12 + 7*x^11 - 9*x^10 - 5*x^8 - 9*x^7 + 2*x^6 - 2*x^4 - 3*x^3 - 9*x^2 - 3*x + 9) * m +
    (x^18 - 7*x^17 + 22*x^16 - 27*x^15 - 10*x^14 + 61*x^13 - 71*x^12 + 42*x^11 - 4*x^10 - 32*x^9 + 36*x^8 - 8*x^7 - 6*x^6 + 14*x^5 - 21*x^4 - 10*x^3 + 48*x^2 - 32*x + 5) * z

set_option maxHeartbeats 1200000 in
theorem power19_2_2 : power 19 x 2 = -4*x^4 - 5*x^3 + 2*x^2 + 3*x + 2 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 1,power19_2_1 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_2_1 x e]
  linear_combination (-6*x^11 + 9*x^10 + 4*x^9 + 5*x^8 + 4*x^7 - 7*x^6 - 8*x^5 - 2*x^4 + 6*x^3 + 8*x^2 - 3*x + 4) * m +
    (2*x^16 - 11*x^15 + 62*x^14 - 152*x^13 + 376*x^12 - 558*x^11 + 1125*x^10 - 1223*x^9 + 1909*x^8 - 1366*x^7 + 1758*x^6 - 762*x^5 + 914*x^4 - 269*x^3 + 274*x^2 - 41*x + 30) * z

set_option maxHeartbeats 1200000 in
theorem power19_2_3 : power 19 x 3 = -x^4 - 6*x^3 - 4*x^2 + 2 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 2,power19_2_2 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_2_1 x e]
  linear_combination (-7*x^11 + x^10 - 8*x^9 + 9*x^8 - 4*x^7 - 7*x^6 + 6*x^5 + 8*x^4 + 6*x^3 - 9*x^2 - 5*x - 1) * m +
    (-3*x^16 + 9*x^15 - 61*x^14 + 160*x^13 - 588*x^12 + 1005*x^11 - 2233*x^10 + 2563*x^9 - 4205*x^8 + 3081*x^7 - 4103*x^6 + 1869*x^5 - 2253*x^4 + 566*x^3 - 606*x^2 + 66*x - 69) * z

set_option maxHeartbeats 1200000 in
theorem power19_2_4 : power 19 x 4 = 3*x^4 - 6*x^3 - 7*x^2 - 3*x + 4 := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 3,power19_2_3 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_neg,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_2_1 x e]
  linear_combination (3*x^11 + 5*x^10 - 2*x^9 + 7*x^8 - x^7 + 3*x^6 - 8*x^5 + 2*x^4 - 7*x^3 + 3*x^2 - 3*x + 2) * m +
    (-x^16 + 5*x^15 - 25*x^14 + 50*x^13 - 139*x^12 + 231*x^11 - 562*x^10 + 665*x^9 - 1167*x^8 + 880*x^7 - 1305*x^6 + 597*x^5 - 813*x^4 + 191*x^3 - 260*x^2 + 22*x - 36) * z

set_option maxHeartbeats 1200000 in
theorem power19_2_5 : power 19 x 5 = x := by
  have m : x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11 = 0 := e
  have z : (19 : R) = 0 := CharP.cast_eq_zero R 19
  rw [advance 19 x 4,power19_2_4 x e]
  simp only [map_pow,map_mul,map_add,map_sub,map_ofNat]
  rw [frobenius_def,← single 19 x,power19_2_1 x e]
  linear_combination (-9*x^11 + 4*x^10 + 6*x^9 - 2*x^8 + x^7 - 8*x^6 - 9*x^5 - 8*x^4 - 5*x^3 - 2*x^2 - 8*x - 5) * m +
    (3*x^16 - 16*x^15 + 87*x^14 - 202*x^13 + 511*x^12 - 779*x^11 + 1630*x^10 - 1794*x^9 + 2767*x^8 - 1921*x^7 + 2381*x^6 - 998*x^5 + 1060*x^4 - 266*x^3 + 212*x^2 - 10*x + 11) * z

end ClockNetwork.Arithmetic
