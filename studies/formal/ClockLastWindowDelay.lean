import Formal.ClockShellSignWindow
import Formal.ClockLateSignMaximum

/-!
A prefix ending just before the universal cutoff can hide a genuine direction only if all positive lags below the penultimate dimension vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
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

def Gap (f : ℕ → X → ℂ) (t : ℕ) := ∀ i, 0 < i → i < t → lag f i = 0

def Delayed (f g : ℕ → X → ℂ) (t : ℕ) := ¬Window f g (2*t) ∧ Window f g (2*t+1)

def Witness (f : ℕ → X → ℂ) (t : ℕ) := Gap f t ∧ (triangle f t t).im ≠ 0

theorem restrict (u : Orbit f) (v : Orbit g) (h : ¬Window f g m) (a : k ≤ m) :
    ¬Window f g k := by
  obtain ⟨c,w,q⟩ := (phase_match u v).mp h
  exact (phase_match u v).mpr ⟨c,w,fun i r j s => q i (r.trans_le a) j (s.trans_le a)⟩

theorem later (u : Orbit f) (v : Orbit g) (h : Window f g m) (a : m ≤ k) :
    Window f g k := by
  by_contra q
  exact restrict u v q a h

theorem cutoff (u : Orbit f) (v : Orbit g) :
    Delayed f g t ↔ ∀ m, Window f g m ↔ 2*t+1 ≤ m := by
  constructor
  · intro h m
    exact ⟨fun r => Nat.le_of_not_gt fun j => restrict u v h.1 (by omega) r,later u v h.2⟩
  intro p
  exact ⟨fun r => by have := (p _).mp r; omega,(p _).mpr le_rfl⟩

theorem required (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ t+1)
    (h : Delayed f g t) : Gap f t := by
  intro i a w
  by_contra e
  have s := (SignWindow.active u v b a (by omega) e).mpr (fun r => adverse r _ h.2)
  exact restrict u v h.1 (by omega) s

end ClockNetwork.LastWindow
