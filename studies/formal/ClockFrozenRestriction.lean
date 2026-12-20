import Formal.ClockEpochMinimax

/-!
Restrict a positive input to a subset of the basis.
Every binary probability on this subnormalized matrix
lies between zero and its diagonal mass.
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

def restrict (D : Z → Prop) (σ : Mat Z) : Mat Z :=
  fun i j => if D i ∧ D j then σ i j else 0
def mass (D : Z → Prop) (σ : Mat Z) := (restrict D σ).trace.re

theorem positive (D : Z → Prop) (h : ρ.PosSemidef) : (restrict D ρ).PosSemidef := by
  let P := Matrix.diagonal fun i => if D i then (1:ℂ) else 0
  have b : restrict D ρ = P * ρ * P.conjTranspose := by
    ext i j
    rw [restrict,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    change _ = ((if D i then (1:ℂ) else 0) * ρ i j) * star (if D j then 1 else 0)
    split_ifs <;> simp_all
  rw [b];exact h.mul_mul_conjTranspose_same _

theorem interval (h : ρ.PosSemidef) (a : Effect T) :
    BinaryStates.probability T ρ ∈ Set.Icc (0:ℝ) ρ.trace.re := by
  obtain ⟨w,rfl⟩ := ProgramPacking.rays h
  simp only [MixedReference.sum_prob,Matrix.trace_sum,prob_ray,trace_ray,Complex.re_sum,
    Complex.ofReal_re]
  exact ⟨sum_nonneg fun _ _ => a.lower _,sum_le_sum fun _ _ => a.upper _⟩

theorem partition (D : Z → Prop) (ρ : Mat Z) :
    mass D ρ + mass (fun i => ¬ D i) ρ = ρ.trace.re := by
  simp only [mass,Matrix.trace,Complex.re_sum,Matrix.diag_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : D i <;> simp [restrict,a]

theorem entries (D : Z → Prop) (ρ : Mat Z) :
    mass D ρ = ∑ i, if D i then (ρ i i).re else 0 := by
  simp only [mass,Matrix.trace,Complex.re_sum,Matrix.diag_apply]
  apply sum_congr rfl
  intro i _
  by_cases a : D i <;> simp [restrict,a]

end ClockNetwork.Frozen
