import Formal.ClockFourDatesReturns

/-!
The imaginary part of the alternating cycle is the central triangle multiplied by a real factor. Matching total lags cancels the common gauge.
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


theorem balanced (c : Coordinates f n w a b z) (h : i+j=k+l) :
    SignWindow.lag f i * SignWindow.lag f j * conj (SignWindow.lag f k * SignWindow.lag f l) =
    echo n a b z i * echo n a b z j * conj (echo n a b z k * echo n a b z l) := by
  rw [← c.lags,← c.lags,← c.lags,← c.lags,mul_mul_mul_comm (w^i),
      mul_mul_mul_comm (w^k),← pow_add,← pow_add,h,map_mul _ (w^(k+l))]
  linear_combination -SignWindow.lag f i * SignWindow.lag f j * conj (SignWindow.lag f k * SignWindow.lag f l) * LastWindow.cancel c.phase (k+l)

theorem splitProduct (c : Coordinates f n w a b z) (p : 0 < i) (e : i+k < n+1) :
    SignWindow.lag f (2*(n+1)-i) * SignWindow.lag f (n+1+(i+k)) *
      conj (SignWindow.lag f (2*(n+1)) * SignWindow.lag f (n+1+k)) =
      ((b^2*factor a b k : ℝ) : ℂ) *
        (triangle f (n+1) (n+1) - (Complex.normSq (echo n a b z (2*(n+1))) : ℂ)) := by
  have h : triangle f (n+1) (n+1) =
      (a:ℂ)^2 * conj (echo n a b z (2*(n+1))) := by
    rw [c.triangles,two_mul,pow_two,← LateSign.return_value n a b z]
    rfl
  rw [balanced c (by omega),step c.law.norm z p e,map_mul,h,Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_mul,Complex.ofReal_pow]
  have v := returnPair c.law.norm c.law.unit (show k < n+1 by omega)
  have y := adjacent c.law.norm z p (show i < n+1 by omega)
  linear_combination
    echo n a b z (2*(n+1)-i) * echo n a b z (i+(n+1)) *
      conj (echo n a b z (2*(n+1))) * v +
    (factor a b k : ℂ) * conj (echo n a b z (2*(n+1))) * y

theorem signal (c : Coordinates f n w a b z) (p : 0 < i) (e : i+k < n+1) :
    (SignWindow.lag f (2*(n+1)-i) * SignWindow.lag f (n+1+(i+k)) *
      conj (SignWindow.lag f (2*(n+1)) * SignWindow.lag f (n+1+k))).im =
    b^2 * factor a b k * (triangle f (n+1) (n+1)).im := by
  rw [splitProduct c p e,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_im,Complex.ofReal_im,sub_zero,zero_mul,add_zero]

end ClockNetwork.FourDates
