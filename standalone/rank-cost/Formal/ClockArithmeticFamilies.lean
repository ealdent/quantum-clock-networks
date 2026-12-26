import Formal.ClockArithmeticRank

/-!
The six nonlinear factors, now evaluated in an arbitrary ring.
Difference quotients and explicit Bezout identities certify separation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S R : Type} [CommRing S] [CommRing R]
def poly (x : R) : Fin 6 → R
  | 0 => x^3 - 8*x^2 + 18*x - 10
  | 1 => x^3 - 8*x^2 + 16*x - 2
  | 2 => x^5 - 12*x^4 + 51*x^3 - 92*x^2 + 64*x - 11
  | 3 => x^5 - 13*x^4 + 60*x^3 - 118*x^2 + 91*x - 18
  | 4 => x^4 - 11*x^3 + 38*x^2 - 44*x + 12
  | 5 => x^3 - 8*x^2 + 13*x - 4

def quotient (x y : R) : Fin 6 → R
  | 0 => x^2 + x*y - 8*x + y^2 - 8*y + 18
  | 1 => x^2 + x*y - 8*x + y^2 - 8*y + 16
  | 2 => x^4 + x^3*y - 12*x^3 + x^2*y^2 - 12*x^2*y + 51*x^2 + x*y^3 - 12*x*y^2 + 51*x*y - 92*x + y^4 - 12*y^3 + 51*y^2 - 92*y + 64
  | 3 => x^4 + x^3*y - 13*x^3 + x^2*y^2 - 13*x^2*y + 60*x^2 + x*y^3 - 13*x*y^2 + 60*x*y - 118*x + y^4 - 13*y^3 + 60*y^2 - 118*y + 91
  | 4 => x^3 + x^2*y - 11*x^2 + x*y^2 - 11*x*y + 38*x + y^3 - 11*y^2 + 38*y - 44
  | 5 => x^2 + x*y - 8*x + y^2 - 8*y + 13

def disc : Fin 6 → ℕ := ![74,202,684617,484581,17428,446]

theorem natural (f : S →+* R) (x : S) (i : Fin 6) : f (poly x i) = poly (f x) i := by
  fin_cases i <;> norm_num [poly,map_ofNat]

theorem transport (f : S →+* R) (x y : S) (i : Fin 6) :
    f (quotient x y i) = quotient (f x) (f y) i := by
  fin_cases i <;> norm_num [quotient,map_ofNat]

theorem divide (x y : S) (i : Fin 6) : (x-y)*quotient x y i = poly x i - poly y i := by
  fin_cases i <;> norm_num [poly,quotient] <;> ring

set_option maxHeartbeats 460000 in
theorem bezout {x : R} {i : Fin 6} (e : poly x i = 0) (h : quotient x x i = 0) :
    (disc i:R) = 0 := by
  fin_cases i <;> norm_num [poly,quotient,disc] at *
  · linear_combination (79 - 30*x) * e + (10*x^2 - 53*x + 48) * h
  · linear_combination (91 - 48*x) * e + (16*x^2 - 73*x + 24) * h
  · linear_combination (-231190*x^3 + 1646684*x^2 - 3127360*x + 1482373) * e + (46238*x^4 - 440308*x^3 + 1293812*x^2 - 1256633*x + 265480) * h
  · linear_combination (-62340*x^3 + 499286*x^2 - 1104640*x + 613461) * e + (12468*x^4 - 132274*x^3 + 442654*x^2 - 503457*x + 126669) * h
  · linear_combination (-1536*x^2 + 9196*x - 11051) * e + (384*x^3 - 3355*x^2 + 7669*x - 3410) * h
  · linear_combination (298 - 75*x) * e + (25*x^2 - 166*x + 126) * h

end ClockNetwork.Arithmetic
