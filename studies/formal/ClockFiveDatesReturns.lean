import Formal.ClockFiveDatesPlan

/-!
The two long return amplitudes have the same total lag as three primary returns. Their product has a particularly simple form independent of the internal date.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

theorem coordinates (c : Coordinates f n w a b z) (e : j < n+1) :
    chain (list f (n+1) j) = echo n a b z (n+1) ^ 3 *
      conj (echo n a b z (2*(n+1)-j) * echo n a b z (j+(n+1))) := by
  rw [long c.source e,← c.lags,← c.lags,← c.lags,mul_pow,
    mul_mul_mul_comm (w^(2*(n+1)-j)),← pow_add,← pow_mul,
    show 2*(n+1)-j+(j+(n+1))=(n+1)*3 by omega,map_mul _ (w^((n+1)*3))]
  linear_combination -(SignWindow.lag f (n+1))^3 *
    conj (SignWindow.lag f (2*(n+1)-j)*SignWindow.lag f (j+(n+1))) * LastWindow.cancel c.phase ((n+1)*3)

theorem internal (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i < n+1) :
    echo n a b z (n+1+i) = (b:ℂ)^2 * (-(a:ℂ))^(i-1) * z^i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [LateSign.second h z (show l ≤ n by omega),LateSign.empty (by omega : 0 < l+1)
    (by omega),mul_zero,zero_add,Nat.succ_sub_one]

theorem pair (h : a^2+b^2=1) (z : ℂ) (p : 0 < j) (e : j < n+1) :
    echo n a b z (2*(n+1)-j) * echo n a b z (j+(n+1)) =
      (b:ℂ)^4 * (-(a:ℂ))^(n-1) * z^(n+1) := by
  rw [show 2*(n+1)-j=n+1+(n+1-j) by omega,add_comm j,internal h z (by omega : 0 < n+1-j)
    (by omega),internal h z p e,mul_mul_mul_comm (_ * _) (z^(n+1-j)),← pow_add,
    show n+1-j+j=n+1 by omega,mul_mul_mul_comm ((b:ℂ)^2),← pow_add,← pow_add,
    show n+1-j-1+(j-1)=n-1 by omega]

end ClockNetwork.FiveDates
