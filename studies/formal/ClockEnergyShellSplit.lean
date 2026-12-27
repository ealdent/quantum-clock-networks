import Formal.ClockEnergyShellMixture

/-!
The binary sector split is exact when either the input or
the measured effect is block diagonal. This covers stationary
inputs with arbitrary effects and invariant effects on
arbitrary inputs.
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

def Preserves (D : Z → Prop) (σ : Mat Z) :=
  ∀ i j, σ i j ≠ 0 → (D i ↔ D j)

theorem separate [DecidableEq Z] {D : Z → Prop} {σ : Mat Z} (d : Z → ℂ)
    (h : Preserves D σ ∨ Preserves D (LinearMap.toMatrix' T)) :
    answer T σ d = answer T σ (part D d) + answer T σ (part (fun i => ¬D i) d) := by
  simp only [answer,BinaryStates.probability,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Complex.re_sum,rotate]
  rw [Subsingleton.elim (fun a b : Z => Classical.propDecidable (a=b)) (inferInstance : DecidableEq Z)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases b : σ j i = 0
  · simp [b]
  by_cases g : LinearMap.toMatrix' T i j = 0
  · simp [g]
  have a : D i ↔ D j := h.elim (fun m => (m j i b).symm) (fun m => m i j g)
  by_cases p : D i
  · simp [part,p,a.mp p]
  simp [part,p,mt a.mpr p]

theorem response (L : X → K) (R : Y → K) (h : Separable ρ) (g : Effect M)
    (k : Preserves (aligned L R) ρ ∨ Preserves (aligned L R) (LinearMap.toMatrix' M))
    (p : UnitPhases φ) (q : UnitPhases ψ) :
    |answer M ρ (localPhase L φ) - answer M ρ (localPhase L ψ)| ≤
      2 * outsideMass (aligned L R) ρ := by
  rw [separate _ k,separate (localPhase L ψ) k,add_sub_add_comm,two_mul]
  exact (abs_add_le ..).trans (add_le_add (inside L R h g p q) (rest _ L h g p q))

end ClockNetwork.EnergyShell
