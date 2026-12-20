import Formal.ClockRelativeClockOptimal

/-!
Centered equally spaced dates exhibit an exact relabeling ambiguity. Reversing both calendars hides individual signs. Reversing one calendar alone also hides agreement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)
variable {T : Operator (Ports X × Ports Y)} {p q : Order}

def centered (t : ℝ) : Fin 3 → ℝ := ![-t,0,t]

def reverse (p : Order) := p.trans (Equiv.swap (0 : Fin 3) 2)

theorem opposite (p : Order) : parity (reverse p) = -parity p := by
  have c : ∀ i j : Fin 3, i ≠ j →
      (Equiv.swap (0 : Fin 3) 2 j = Equiv.swap (0 : Fin 3) 2 i + 1 ↔ j ≠ i+1) := by decide
  have h : even (reverse p) ↔ ¬ even p := c _ _ (p.injective.ne (by decide))
  simp only [parity,h]
  split_ifs <;> first | contradiction | ring

theorem flip (p : Order) (s : ℝ) (a : Bool) :
    schedule (centered s) (reverse p) a = schedule (centered s) p (!a) := by
  have w : centered s ∘ reverse p = -(centered s ∘ p) := by
    funext i
    change centered s (Equiv.swap (0:Fin 3) 2 (p i)) = -centered s (p i)
    generalize p i = j
    fin_cases j <;> simp [centered,show Equiv.swap (0:Fin 3) 2 1 = 1 by decide]
  cases a <;> simp [schedule,w]

local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)

theorem same_input (C : Model U) (x : X → ℂ) (a : ℝ) (p : Order) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (b : ℝ) (q : Order) (s : ℝ) (R : Mat (Y × Y))
    (u v : Bool) :
    trial C x (centered a) (reverse p) u t W ⊗ₖ trial B y (centered b) (reverse q) v s R =
    trial C x (centered a) p (!u) t W ⊗ₖ trial B y (centered b) q (!v) s R := by
  simp only [trial,flip]

theorem mismatch (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (b : ℝ) (q : Order) (s : ℝ) (R : Mat (Y × Y))
    (u v : Bool) :
    success T C x d p t W B y (centered b) (reverse q) s R u v =
      1 - success T C x d p t W B y (centered b) q s R u (!v) := by
  cases u <;> cases v <;> simp [success,correct,trial,flip]

theorem hidden (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (b : ℝ) (q : Order) (s : ℝ) (R : Mat (Y × Y)) :
    average (success T C x d p t W B y (centered b) (reverse q) s R) =
      1-average (success T C x d p t W B y (centered b) q s R) := by
  simp only [average,mismatch,Bool.not_true,Bool.not_false]
  ring

theorem independent (T : Operator (Ports X × Ports Y))
    (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (t : ℝ) (W : Mat (X × X))
    (B : Model V) (y : Y → ℂ) (b : ℝ) (s : ℝ) (R : Mat (Y × Y)) :
    ∃ q, average (success T C x d p t W B y (centered b) q s R) ≤ 1/2 := by
  by_cases h : average (success T C x d p t W B y (centered b) p s R) ≤ 1/2
  · exact ⟨p,h⟩
  exact ⟨reverse p,by rw [hidden];linarith⟩

end ClockNetwork.RelativeClock
