import Formal.ClockFiveDatesSignal

/-!
For every maximally delayed pure clock in dimension at least three a single conserved five-port effect strictly outperforms every triple in the first window.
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

def Dominates (f : ℕ → X → ℂ) (t : ℕ) :=
  ∀ l i j k, i ∈ Set.Icc l (l+2*t) → j ∈ Set.Icc l (l+2*t) → k ∈ Set.Icc l (l+2*t) →
    LastSignal.success f i j k < score f t

theorem dominates (c : Coordinates f n w a b z) (q : Witness f (n+1)) :
    Dominates f (n+1) := by
  intro l i j k hi hj hk
  apply lt_of_le_of_lt _ (better c q)
  rw [LastSignal.success,LastSignal.placement c.source q.1 (by omega) hi hj hk]
  split
  · exact le_rfl
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_nonneg _) (by positivity))

theorem five (u : Orbit f) (v : Orbit g) (h : Mirror f g) (d : Fintype.card X = t+1)
    (q : Witness f t) (p : 0 < j) (e : j < t) :
    Dominates f t ∧ ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M (list f t j) (list g t j) U = score f t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u d.le q.1
  refine ⟨dominates c q,?_⟩
  rw [← formula c p e]
  exact reader (normal u _ _) (normal v _ _) (mirror h _ _) (sparse u q.1 p e)

theorem clock (h : BasisChange U) (e : dot x x = 1) (d₀ : Fintype.card X = d) (p : 3 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) (w : 0 < j) (y : j < d-1) :
    let t := d-1
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    (Function.Injective (plan t j) ∧ ∀ i, plan t j i ≤ 2*t) ∧ Dominates f t ∧
      ∃ M, Fits M ∧ ∀ V, BasisChange V →
        RayFrame.chance M (list f t j) (list g t j) V = score f t :=
  ⟨inside w y,five (SignWindow.clock h e) (SignWindow.opposite h e) (SignWindow.mirror h e)
    (by omega) ((LastWindow.threshold h e d₀ (by omega)).mp q) w y⟩

end ClockNetwork.FiveDates
