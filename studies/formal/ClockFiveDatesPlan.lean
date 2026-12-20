import Formal.ClockFiveDatesPayoff

/-!
Take five distinct dates within the first informative window. Both extra dates are internal, separated by one return period.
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

variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

def plan (t j : ℕ) : Fin 5 → ℕ := ![0,t,2*t,j,j+t]
def list (f : ℕ → X → ℂ) (t j : ℕ) := f ∘ plan t j

theorem inside (p : 0 < j) (e : j < t) :
    Function.Injective (plan t j) ∧ ∀ i, plan t j i ≤ 2*t := by
  constructor
  · intro i k h
    fin_cases i <;> fin_cases k <;> simp [plan] at * <;> omega
  intro i
  fin_cases i <;> simp [plan] <;> omega

local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

theorem sparse (u : Orbit f) (q : Gap f t) (p : 0 < j) (e : j < t) :
    Sparse (list f t j) := by
  constructor
  · exact LastWindow.quiet u q (i:=0) (j:=j) p (by omega)
  · change dot (f t) (f j) = 0
    rw [← dual,LastWindow.quiet u q e (by omega),map_zero]
  · change dot (f (j+t)) (f (2*t)) = 0
    exact LastWindow.quiet u q (by omega) (by omega)
  change dot (f (j+t)) (f t) = 0
  rw [← dual,LastWindow.quiet u q (by omega) (by omega),map_zero]

theorem normal (u : Orbit f) (t j : ℕ) : Normal (list f t j) := fun _ => u.normal _

theorem mirror (h : Mirror f g) (t j : ℕ) : Mirror (list f t j) (list g t j) :=
  fun _ _ => h _ _

theorem product (u : Orbit f) (t j : ℕ) : triangle (list f t j) = LateSign.triangle f t t := by
  change dot (f 0) (f t) * dot (f t) (f (2*t)) * dot (f (2*t)) (f 0) = _
  rw [two_mul,LateSign.edges u]

theorem long (u : Orbit f) (e : j < t) :
    chain (list f t j) = SignWindow.lag f t ^ 3 * conj (SignWindow.lag f (2*t-j) * SignWindow.lag f (j+t)) := by
  change dot (f 0) (f t) * dot (f t) (f (2*t)) * dot (f (2*t)) (f j) *
    dot (f j) (f (j+t)) * dot (f (j+t)) (f 0) = _
  have h : dot (f (2*t)) (f j) = conj (SignWindow.lag f (2*t-j)) := by
    rw [← SignWindow.stationary u j (2*t-j),show j+(2*t-j)=2*t by omega,dual]
  rw [h,two_mul,SignWindow.stationary u,SignWindow.stationary u,
    show dot (f (j+t)) (f 0) = conj (SignWindow.lag f (j+t)) from (dual ..).symm,
    show dot (f 0) (f t) = SignWindow.lag f t from rfl,map_mul]
  ring

end ClockNetwork.FiveDates
