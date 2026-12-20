import Formal.ClockFourDatesGraph

/-!
In the middle block of the orbit the residual propagates geometrically. Pairing it with the opposite edge removes the phase in the additional spacing.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FourDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open SparseCycle (Best Isolated amplitude)
open SignWindow (Orbit lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {z w : ℂ} {n m i j k t d l s : ℕ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)} {r : Fin 4 → ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) := fun i j => Classical.propDecidable (i=j)


def factor (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => -b^2 * (a^2)^k

theorem bounded (h : a^2+b^2=1) (k : ℕ) : |factor a b k| ≤ 1 := by
  cases k with
  | zero => simp [factor]
  | succ k =>
    rw [factor,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (by positivity)]
    exact mul_le_one₀ (by nlinarith [sq_nonneg a]) (by positivity)
      (pow_le_one₀ (sq_nonneg _) (by nlinarith [sq_nonneg b]))

theorem step (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i+k < n+1) :
    echo n a b z (n+1+(i+k)) =
      echo n a b z (i+(n+1)) * ((-(a:ℂ))^k * z^k) := by
  rw [FiveDates.internal h z (by omega) e,add_comm i (n+1),
    FiveDates.internal h z p (by omega),show i+k-1=i-1+k by omega,pow_add,pow_add]
  ring

theorem returnPair (h : a^2+b^2=1) (u : Complex.normSq z = 1) (e : k < n+1) :
    ((-(a:ℂ))^k * z^k) * conj (echo n a b z (n+1+k)) =
      (a:ℂ) * (factor a b k : ℂ) := by
  cases k with
  | zero =>
    simp [factor,LateSign.return_value]
  | succ k =>
    rw [FiveDates.internal h z (by omega) e,Nat.succ_sub_one,factor,map_mul,map_mul,map_pow,
      map_pow _ (-(a:ℂ)),map_neg,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_pow,
      Complex.ofReal_pow,pow_succ (-(a:ℂ))]
    have v : ((-(a:ℂ))^k)^2 = ((a:ℂ)^2)^k := by rw [← pow_mul,mul_comm,pow_mul,neg_sq]
    linear_combination (a:ℂ) * (b:ℂ)^2 * (-((-(a:ℂ))^k)^2 * LastWindow.cancel u (k+1) - v)

theorem adjacent (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i < n+1) :
    echo n a b z (2*(n+1)-i) * echo n a b z (i+(n+1)) * (a:ℂ) =
      (b:ℂ)^2 * ((a:ℂ)^2 - echo n a b z (2*(n+1))) := by
  have y : (-(a:ℂ))^n = (-(a:ℂ))^(n-1) * (-(a:ℂ)) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [FiveDates.pair h z p e,LateSign.final_echo n h,y]
  ring

end ClockNetwork.FourDates
