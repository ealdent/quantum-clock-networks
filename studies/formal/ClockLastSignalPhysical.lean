import Formal.ClockLastSignalUniversal
import Formal.ClockOddScoreOptimum

/-!
Sharp minimax values on independent stationary pairs at any three integer offsets from a common real origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

def calendar (i j k : ℕ) : Fin 3 → ℕ := ![i,j,k]

theorem physical (C : UnitaryClock.Model U) (e : dot x x=1) (i j k : ℕ) :
    OddScore.Optimal C x (ShellSign.dates (calendar i j k))
      (success (SignWindow.run U x) i j k) := by
  have m := OddScore.optimum C e (ShellSign.dates (calendar i j k))
  rw [ShellSign.positive,← OddScore.phase] at m
  let f := SignWindow.run U x
  change OddScore.Optimal C x _ (OddScore.points
    (CycleProbe.phase (ray (f i)) (ray (f j)) (ray (f k)))) at m
  rw [phase] at m
  exact m

theorem shell_bound (h : BasisChange U) (e : dot x x=1) (C : UnitaryClock.Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (a : i ∈ Set.Icc s (s+2*(d-1))) (b : j ∈ Set.Icc s (s+2*(d-1)))
    (c : k ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    OddScore.Optimal C x (ShellSign.dates (calendar i j k)) (success f i j k) ∧
    (1/2 < success f i j k ↔ Covers s (d-1) i j k) ∧
    success f i j k ≤ best d ∧ (success f i j k = best d ↔
      Covers s (d-1) i j k ∧ OptimalShape f (d-1)) := by
  have r := (LastWindow.shell h e C d₀ p).mp q
  have u := SignWindow.clock h e
  have y := scores u r.1 (by omega) (by omega) a b c
  rw [show d-1+1 = d by omega] at y
  exact ⟨physical C e i j k, useful u r (by omega) a b c,y⟩

end ClockNetwork.LastSignal
