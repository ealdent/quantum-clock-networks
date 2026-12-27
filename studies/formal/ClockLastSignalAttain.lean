import Formal.ClockLastSignalPhysical

/-!
One explicit extremizer for every dimension, with a date-independent physical measurement on the three specified ports. Six-dimensional benchmark.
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

open LateSign (step turn start orbit)

theorem example_score (n : ℕ) (s : ℕ) :
    let d := n+2
    let t := n+1
    success (orbit n (stay d) (leak d) (turn n)) s (s+t) (s+2*t) = best d := by
  obtain ⟨p,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  dsimp only
  rw [success,center (LateSign.source n h (LateSign.turn_unit n)),LateSign.strength n h p]
  rfl

theorem attain (d : ℕ) (p : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : UnitaryClock.Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧
      ∀ s, let i := s
           let j := s+(d-1)
           let k := s+2*(d-1)
           CycleMaximum.Exact (inputs (SignWindow.run U x) i j k)
             (inputs (SignWindow.run Uᴴ x) i j k) (best d) ∧
           OddScore.Optimal C x (ShellSign.dates (calendar i j k)) (best d) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le p
  rw [show d=n+2 by omega]
  obtain ⟨_,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have u := LateSign.valid n h (LateSign.turn_unit n)
  obtain ⟨C⟩ := UnitaryClock.realize u
  have e := LateSign.ready n
  have y := (LateSign.attain n).1
  refine ⟨_,_,_,_,C,LateSign.size n,u,e,y,fun m => ?_,fun s => ?_⟩
  · rw [ShellSign.integer C e]
    exact y m
  dsimp only
  rw [← example_score n s]
  exact ⟨optimum (SignWindow.clock u e) (opposite u e) (mirror u e) _ _ _,
    physical C e _ _ _⟩

theorem six : best 6 = 1/2 + 9 * Real.sqrt 3 / 256 ∧
    0.56089241120 < best 6 ∧ best 6 < 0.56089241121 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : best 6 = 1/2 + 9 * Real.sqrt 3 / 256 := by
    rw [best,LateSign.six,add_right_inj]
    field_simp
    nlinarith
  rw [h]
  have p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨rfl,?_,?_⟩
  · nlinarith
  · nlinarith

end ClockNetwork.LastSignal
