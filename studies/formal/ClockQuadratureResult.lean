import Formal.ClockQuadratureConfidence

/-!
Exactly one local-energy coherence suffices to read the
orientation of the shift. When there is none, even arbitrary
joint effects and adaptive access cannot determine the sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

def dial {J : Type} (A : X → ℝ) (ρ : Mat (X × Y)) (M : J → Operator (X × Y)) :
    Table J := fun j t => clicks (M j) ρ A t

def Detectable (A : X → ℝ) (ρ : Mat (X × Y)) :=
  ∃ (J : Type) (M : J → Operator (X × Y)), (∀ j, Effect (M j)) ∧
    Better (oriented (dial A ρ M)) Prod.snd

def Calibrated (A : X → ℝ) (B : Y → ℝ) (ρ : Mat (X × Y)) :=
  ∃ (M : Bool → Operator (X × Y)) (q : Fin 5 → Bool × ℝ),
    (∀ d, Storage.Sharp (M d) ∧ Commute (totalLaw A B) (LinearMap.toMatrix' (M d))) ∧
      Reliable (oriented (dial A ρ M)) Prod.snd q

theorem obstruct (h : State ρ) (x : Detectable A ρ) : Active A ρ := by
  obtain ⟨J,M,g,S,u⟩ := x
  by_contra l
  have e : oriented (dial A ρ M) (0,false) = oriented (dial A ρ M) (0,true) := by
    funext j s
    exact independent l _ _ _
  have a := u (0,false)
  rw [e] at a
  have b : Valid (oriented (dial A ρ M) (0,true)) :=
    ClockTrials.valid (fun j t => valid_click h (g j) A t) _
  exact Bool.false_ne_true (ClockTrials.unique b a (u (0,true)))

theorem detect (x : Calibrated A B ρ) : Detectable A ρ := by
  obtain ⟨M,_,e,l⟩ := x
  exact ⟨Bool,M,fun d => Storage.yes_effect (e d).1,l.better⟩

theorem read (k : Commute (totalLaw A B) ρ) (h : State ρ) (x : Active A ρ) :
    Calibrated A B ρ := by
  obtain ⟨i,j,d⟩ := (transition k).mp x
  exact ⟨detector i j,settings (gap A i j),legal d,reliable h d⟩

theorem classification (k : Commute (totalLaw A B) ρ) (h : State ρ) :
    (Calibrated A B ρ ↔ Active A ρ) ∧ (Detectable A ρ ↔ Active A ρ) :=
  ⟨⟨fun x => obstruct h (detect x),read k h⟩,⟨obstruct h,fun x => detect (read k h x)⟩⟩

end ClockNetwork.Quadrature
