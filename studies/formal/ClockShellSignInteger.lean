import Formal.ClockShellSignCriterion

/-!
Apply the real calendar theorem to a specified list of integer dates and its negative. No internal orientation is conferred by the sampling convention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}
open SignWindow (sectionOf Direction)
variable {j : I → ℕ}

def dates (a : I → ℕ) (i : I) : ℝ := a i

def sign (C : Model U) (x : X → ℂ) (j : I → ℕ) :=
  Detectable C x (dates j) (-dates j)

def window (C : Model U) (x : X → ℂ) (m : ℕ) :=
  sign C x (fun i : Fin m => i.val)

omit [Fintype I] in
theorem positive (C : Model U) (x : X → ℂ) (j : I → ℕ) :
    list C x (dates j) = SignWindow.run U x ∘ j := by
  funext i
  rw [list,dates,(UnitaryClock.samples C _).1]
  rfl

omit [Fintype I] in
theorem negative (C : Model U) (x : X → ℂ) (j : I → ℕ) :
    list C x (-dates j) = SignWindow.run Uᴴ x ∘ j := by
  funext i
  rw [list,Pi.neg_apply,dates,(UnitaryClock.samples C _).2]
  rfl

theorem discrete (C : Model U) (e : dot x x = 1) (j : I → ℕ) :
    sign C x j ↔ Beats (SignWindow.run U x ∘ j) (SignWindow.run Uᴴ x ∘ j) := by
  rw [sign,detectable C e,positive,negative]

theorem integer (C : Model U) (e : dot x x = 1) (m : ℕ) :
    window C x m ↔ Direction U x m :=
  discrete C e _

theorem bad (e : dot x x = 1) (h : ¬sign C x j) (t : ℝ) (M : Operator (I → X × X)) :
    ∃ W, Allowed (total C) W ∧ outcome C x (dates j) (-dates j) M t W ≤ 1/2 :=
  obstruction e h t M

end ClockNetwork.ShellSign
