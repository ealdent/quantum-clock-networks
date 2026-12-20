import Formal.ClockEnergyShellSharp

/-!
A useful transition connects two basis points of the
same total energy and unequal local energy, with a
nonzero density matrix entry. Stationarity enforces the
first equality for every nonzero entry.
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

def Active (A : X → ℝ) (ρ : Mat (X × Y)) : Prop :=
  ∃ i j, ρ i j ≠ 0 ∧ A i.1 ≠ A j.1

def Transition (A : X → ℝ) (B : Y → ℝ) (ρ : Mat (X × Y)) (i j : X × Y) :=
  ρ i j ≠ 0 ∧ A i.1 ≠ A j.1 ∧ EnergyShell.energy A B i = EnergyShell.energy A B j

theorem transition (k : Commute (totalLaw A B) ρ) :
    Active A ρ ↔ ∃ i j, Transition A B ρ i j := by
  constructor
  · rintro ⟨i,j,a,b⟩
    exact ⟨i,j,a,b,(preserves k (EnergyShell.energy A B j) i j a).mpr rfl⟩
  rintro ⟨i,j,a,b,_⟩
  exact ⟨i,j,a,b⟩

omit [Fintype X] [Fintype Y] in
theorem passive (h : ¬ Active A ρ) (s : ℝ) : rotate (delay A s) ρ = ρ := by
  ext i j
  by_cases e : ρ i j = 0
  · simp [rotate,e]
  have a : A i.1 = A j.1 := Classical.byContradiction fun b => h ⟨i,j,e,b⟩
  have v : delay (Y:=Y) A s j * conj (delay (Y:=Y) A s j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,delay,ToneRead.unit,one_pow,Complex.ofReal_one]
  have x : delay A s i = delay A s j := by rw [delay,delay,a]
  rw [rotate,x,mul_right_comm,v,one_mul]

theorem independent (h : ¬ Active A ρ) (M : Operator (X × Y)) (s t : ℝ) :
    clicks M ρ A s = clicks M ρ A t := by
  rw [clicks,clicks,EnergyShell.answer,EnergyShell.answer,passive h,passive h]

end ClockNetwork.Quadrature
