import Formal.ClockRepeatDateCalendar

/-!
Every four-input schedule has an exact minimax prediction for the logical clock and for independent stationary pairs with an unknown common origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

theorem logical (u : BasisChange U) (e : dot x x=1)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    let w := forecast f r s (d-1)
    FourDates.Value (f ∘ r) (g ∘ r) w ∧ w ≤ high f (d-1) ∧
      (w = high f (d-1) ↔ repeats r s (d-1)) ∧
      (center f (d-1) < w ↔ repeats r s (d-1)) := by
  have b := SignWindow.clock u e
  have a := SignWindow.opposite u e
  have l := (LastWindow.cutoff b a (t:=d-1)).mpr (by rw [show 2*(d-1)+1=2*d-1 by omega];exact q)
  exact schedules b a (SignWindow.mirror u e) (by omega) (by omega) l h

theorem shell (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let w := forecast f r s (d-1)
    (Achieves C x r w ∧ Ceiling C x r w) ∧ w ≤ high f (d-1) ∧
      (w = high f (d-1) ↔ repeats r s (d-1)) ∧
      (center f (d-1) < w ↔ repeats r s (d-1)) := by
  have a := logical u e d₀ p (fun m => (ShellSign.integer C e m).symm.trans (q m)) h
  exact ⟨DateLimit.physical a.1 C,a.2⟩

def calendar (s t : ℕ) : Fin 4 → ℕ := ![s,s,s+t,s+2*t]

theorem inside (s t : ℕ) : ∀ i, calendar s t i ∈ Set.Icc s (s+2*t) := by
  intro i
  fin_cases i <;> simp [calendar]
  omega

theorem realizes (s t : ℕ) : repeats (calendar s t) s t :=
  ⟨fun h => (by omega : (0:Fin 4) ≠ 1) (h (show calendar s t 0 = calendar s t 1 from rfl)),
    ⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩⟩

theorem best_schedule (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) (s : ℕ) :
    let f := SignWindow.run U x
    Achieves C x (calendar s (d-1)) (high f (d-1)) ∧
    Ceiling C x (calendar s (d-1)) (high f (d-1)) := by
  have a := shell u e C d₀ p q (inside s (d-1))
  dsimp only
  rw [← a.2.2.1.mpr (realizes s _)]
  exact a.1

end ClockNetwork.RepeatDate
