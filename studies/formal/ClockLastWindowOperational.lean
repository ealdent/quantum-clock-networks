import Formal.ClockLastWindowSelection

/-!
A clock meeting the criterion can be read by one fixed sharp conserving test on three inputs. On its stationary realization no choice of earlier dates wins, at any fixed common real origin.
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

open LateSign (sample)
open UnitaryClock (Model total)
open ShellSign (dates outcome)

theorem endpoint (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) (q : Delayed f g t) :
    let s := 1/2 + |(triangle f t t).im|/Real.sqrt 3
    1/2 < s ∧ CycleMaximum.Exact (sample f t t) (sample g t t) s := by
  have j := ((classification u v r h p).mp q).2
  refine ⟨lt_add_of_pos_right _ ?_,LateSign.odds u v r t t⟩
  exact div_pos (abs_pos.mpr j) (by positivity)

theorem shell (h : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ↔ Witness (SignWindow.run U x) (d-1) := by
  simp only [ShellSign.integer C e]
  exact threshold h e d₀ p

theorem shell_early (h : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) (q : Witness (SignWindow.run U x) (d-1))
    {I : Type} [Fintype I] (j : I → ℕ) (k : ∀ i, j i < 2*(d-1))
    (l : ℕ) (s : ℝ) (M : Operator (I → X × X)) :
    ∃ W, ShellSign.Allowed (total C) W ∧
      outcome C x (dates (fun i => l+j i)) (-dates (fun i => l+j i)) M s W ≤ 1/2 := by
  have u := SignWindow.clock h e
  have v := opposite h e
  have r := ((classification u v (mirror h e) (by omega) (by omega)).mpr q).1
  apply ShellSign.bad e _ s M
  rw [ShellSign.discrete C e]
  exact RayFrame.excludes (align_prefix u v r j k l)

end ClockNetwork.LastWindow
