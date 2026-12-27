import Formal.ClockQuadratureNormalize

/-!
Slice a positive matrix along the left energy levels.
If it carries no coherence between distinct levels, the
resulting sum of restricted rays is exactly the input.
A sharp total energy restricts each of those rays.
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

def slice (L : Z → K) (v : I → Z → ℂ) (p : K × I) := sector L p.1 (v p.2)

omit [Fintype Z] in
theorem decompose {σ : Mat Z} (L : Z → K) (v : I → Z → ℂ) (e : σ = ∑ i, ray (v i))
    (l : ∀ i j, σ i j ≠ 0 → L i = L j) : σ = ∑ p, ray (slice L v p) := by
  ext i j
  rw [Fintype.sum_prod_type,Matrix.sum_apply,sum_eq_single_of_mem (L i) (mem_univ _)]
  · by_cases d : L i = L j
    · rw [e,Matrix.sum_apply,Matrix.sum_apply]
      exact sum_congr rfl fun _ _ => by simp [ray,Matrix.vecMulVec_apply,slice,EnergyShell.sector,d]
    have t : σ i j = 0 := Classical.byContradiction fun g => d (l i j g)
    simp [t,Matrix.sum_apply,ray,Matrix.vecMulVec_apply,slice,EnergyShell.sector,Ne.symm d]
  intro a _ b
  simp [Matrix.sum_apply,ray,Matrix.vecMulVec_apply,slice,EnergyShell.sector,Ne.symm b]

omit [Fintype X] [Fintype Y] in
theorem band {v : I → X × Y → ℂ} (e : ρ = ∑ k, ray (v k)) (u : Confined A B E ρ)
    (k : I) (z : X × Y) (a : v k z ≠ 0) : EnergyShell.energy A B z = E := by
  refine (u z z ?_).1
  intro b
  have c : 0 < (ρ z z).re := by
    rw [e,EnergyShell.pieces]
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨k,mem_univ _,Complex.normSq_pos.mpr a⟩
  simp [b] at c

end ClockNetwork.Quadrature
