import Formal.ClockEnergyShellLabels

/-!
The target energy may be chosen arbitrarily. No dimension
factor, spectral gap, simplicity of the energies or small
delay is assumed. The restricted probability is for a
joint event with no division by the sector probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}
variable {L : X → K} {R : Y → K} {a : X → ℂ} {b : Y → ℂ}
variable {M : Operator (X × Y)} {ρ : Mat (X × Y)}
variable {A : X → ℝ} {B : Y → ℝ} {E : ℝ}

def totalLaw (A : X → ℝ) (B : Y → ℝ) : Mat (X × Y) :=
  Matrix.diagonal (fun z => (energy A B z:ℂ))

def clicks (M : Operator (X × Y)) (ρ : Mat (X × Y)) (A : X → ℝ) (s : ℝ) :=
  answer M ρ (delay A s)
def selected (M : Operator (X × Y)) (ρ : Mat (X × Y)) (A : X → ℝ) (B : Y → ℝ)
    (E s : ℝ) := answer M ρ (part (shell A B E) (delay A s))

omit [Fintype X] [Fintype Y] in
theorem additive (A : X → ℝ) (B : Y → ℝ) (z : X × Y) :
    totalLaw A B z z = (A z.1:ℂ) + B z.2 := by simp [totalLaw,energy]

theorem preserves {σ : Mat (X × Y)} (h : Commute (totalLaw A B) σ) (E : ℝ) :
    Preserves (shell A B E) σ := by
  intro i j g
  have b := congrArg (fun m : Mat (X × Y) => m i j) h.eq
  change (totalLaw A B * σ) i j = (σ * totalLaw A B) i j at b
  rw [totalLaw,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (σ i j)] at b
  have e := Complex.ofReal_injective (mul_right_cancel₀ g b)
  rw [shell,shell,e]

theorem action (A : X → ℝ) (B : Y → ℝ) (E s : ℝ) :
    localPhase (Y:=Y) (lhs A B E) (ticks A B E s) = delay A s := by
  funext z
  rfl

theorem restricted (A : X → ℝ) (B : Y → ℝ) (E s t : ℝ) (h : Separable ρ) (g : Effect M) :
    |selected M ρ A B E s - selected M ρ A B E t| ≤ leakage A B E ρ := by
  unfold selected leakage
  rw [← labels]
  have l := inside (lhs A B E) (rhs A B E) h g (phases A B E s) (phases A B E t)
  rw [action,action] at l
  exact l

theorem robust (E s t : ℝ) (h : Separable ρ) (g : Effect M)
    (k : Commute (totalLaw A B) ρ ∨ Commute (totalLaw A B) (LinearMap.toMatrix' M)) :
    |clicks M ρ A s - clicks M ρ A t| ≤ 2 * leakage A B E ρ := by
  have a := k.imp (fun x => preserves x E) (fun x => preserves x E)
  rw [← labels] at a
  rw [leakage,← labels]
  have l := response (lhs A B E) (rhs A B E) h g a (phases A B E s) (phases A B E t)
  rw [action,action] at l
  exact l

theorem fixed (s t : ℝ) (h : Separable ρ) (g : Effect M)
    (k : Commute (totalLaw A B) ρ ∨ Commute (totalLaw A B) (LinearMap.toMatrix' M))
    (e : leakage A B E ρ = 0) :
    clicks M ρ A s = clicks M ρ A t := by
  have a := robust E s t h g k
  rwa [e,mul_zero,abs_nonpos_iff,sub_eq_zero] at a

end ClockNetwork.EnergyShell
