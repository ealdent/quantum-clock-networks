import Formal.ClockQuadratureThin

/-!
At fixed total energy the presence of an observable
direction certifies entanglement. Under the one-sided
nondegeneracy condition it is equivalent to entanglement.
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
variable {E : ℝ} {K : Type} [Fintype K]

theorem rigid (k : Confined A B E ρ) (p : EnergyShell.Separable ρ) :
    ¬ Detectable A ρ := by
  rintro ⟨J,M,g,D,w⟩
  have b : oriented (dial A ρ M) (0,false) = oriented (dial A ρ M) (0,true) := by
    funext j s
    exact insensitive _ _ p (g j) (EnergyShell.empty k)
  have a := w (0,false)
  rw [b] at a
  have h : Valid (oriented (dial A ρ M) (0,true)) :=
    ClockTrials.valid (fun j t => valid_click (EnergyShell.valid p) (g j) A t) _
  exact Bool.false_ne_true (ClockTrials.unique h a (w (0,true)))

theorem equivalence (c : Thin A B E) (k : Confined A B E ρ) (h : State ρ) :
    (Active A ρ ↔ ¬EnergyShell.Separable ρ) ∧
    (Calibrated A B ρ ↔ ¬EnergyShell.Separable ρ) ∧
    (Detectable A ρ ↔ ¬EnergyShell.Separable ρ) := by
  obtain ⟨a,b⟩ := classification (EnergyShell.stationary k) h
  have p : Active A ρ ↔ ¬EnergyShell.Separable ρ := by
    refine ⟨fun u f => rigid k f (b.mpr u),fun u => ?_⟩
    by_contra e
    exact u (quiet_products c k h e)
  exact ⟨p,a.trans p,b.trans p⟩

end ClockNetwork.Quadrature
