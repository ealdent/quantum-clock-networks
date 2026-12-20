import Formal.ClockFrozenRestriction

/-!
A conserved binary effect cannot use coherences between
different common energies. Sectors on which the two inputs
agree therefore contribute only blind guessing, counted
at their full original probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Frozen
open Readout Resonance Register Offset Apparatus Grouped

open Epoch BinarySign ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}
open scoped ComplexOrder
variable {T : Operator Z} {D : Z → Prop} {v : Mat (Z × Z)}

def region (F : Z → ℝ) (D : ℝ → Prop) (i : Z) := D (F i)

variable {P : ℝ → Prop}

theorem split (h : ExchangeRead.Stationary F (mat T)) (ρ : Mat Z) (P : ℝ → Prop) :
    BinaryStates.probability T ρ =
      BinaryStates.probability T (restrict (region F P) ρ) +
      BinaryStates.probability T (restrict (fun i => ¬region F P i) ρ) := by
  simp only [Epoch.total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : mat T i j = 0
  · simp [e]
  by_cases b : P (F j) <;> simp [restrict,region,h i j e,b]

def Agree (F : Z → ℝ) (P : ℝ → Prop) (ρ σ : Mat Z) :=
  ∀ i j, P (F i) → F i = F j → ρ i j = σ i j

theorem same (h : ExchangeRead.Stationary F (mat T)) (b : Agree F P ρ σ) :
    BinaryStates.probability T (restrict (region F P) ρ) =
      BinaryStates.probability T (restrict (region F P) σ) := by
  rw [Epoch.total,Epoch.total]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : mat T i j = 0
  · simp [e]
  by_cases g : P (F j)
  · rw [restrict,restrict,b j i g (h i j e).symm]
  simp [restrict,region,g]

theorem budget (r : State ρ) (u : State σ) (a : Effect T)
    (h : ExchangeRead.Stationary F (mat T)) (b : Agree F P ρ σ) :
    BinaryStates.probability T ρ - BinaryStates.probability T σ ≤
      1 - mass (region F P) ρ := by
  let Q := fun i => ¬ region F P i
  have g := (interval (positive Q r.positive) a).2
  have k := (interval (positive Q u.positive) a).1
  have v := partition (region F P) ρ
  rw [r.normalized,Complex.one_re] at v
  rw [split h ρ P,split h σ P,same h b]
  change _ ≤ mass Q ρ at g
  change mass (region F P) ρ + mass Q ρ = 1 at v
  dsimp only [Q] at *
  linarith

end ClockNetwork.Frozen
