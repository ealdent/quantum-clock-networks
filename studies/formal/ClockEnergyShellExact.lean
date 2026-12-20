import Formal.ClockEnergyShellSupport

/-!
Zero leakage and sharp energy support are equivalent
for density matrices. At this endpoint we can drop both
commutation assumptions from the probability bound.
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

theorem valid (h : Separable ρ) : State ρ := by
  obtain ⟨I,_,w,a,b,p,c,d,e,rfl⟩ := h
  refine ⟨sum_psd w _ p,?_⟩
  simp only [ensemble,Matrix.trace_sum,Matrix.trace_smul,trace_ray,mass_product,d,e,
    Complex.ofReal_one,Complex.real_smul,mul_one,← Complex.ofReal_sum,c]

theorem empty (h : Confined A B E ρ) : leakage A B E ρ = 0 := by
  rw [amount]
  apply sum_eq_zero
  intro z _
  by_cases b : ρ z z = 0
  · simp [b]
  rw [if_pos (h z z b).1]

theorem iff_fixed (h : State ρ) : leakage A B E ρ = 0 ↔ Confined A B E ρ :=
  ⟨confined h,empty⟩

theorem stationary (h : Confined A B E ρ) : Commute (totalLaw A B) ρ := by
  change _ * _ = _ * _
  ext i j
  rw [totalLaw,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases b : ρ i j = 0
  · simp [b]
  rw [(h i j b).1,(h i j b).2,mul_comm]

theorem insensitive (s t : ℝ) (h : Separable ρ) (g : Effect M)
    (e : leakage A B E ρ = 0) :
    clicks M ρ A s = clicks M ρ A t :=
  fixed s t h g (Or.inl (stationary (confined (valid h) e))) e

theorem witness (s t : ℝ) (g : Effect M)
    (k : Commute (totalLaw A B) ρ ∨ Commute (totalLaw A B) (LinearMap.toMatrix' M))
    (e : 2 * leakage A B E ρ < |clicks M ρ A s - clicks M ρ A t|) :
    ¬ Separable ρ := fun h => (robust E s t h g k).not_gt e

end ClockNetwork.EnergyShell
