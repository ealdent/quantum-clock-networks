import Formal.ClockExchangeReadEffect

/-!
The reader preserves the total energy of each copy
separately. It also respects every common rephasing
of the basis, and in particular needs no shared origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def tag (d : Z → ℂ) (p : Z × Z) := d p.1 * d p.2

theorem cell (H F : Z → ℝ) (s : ℝ) (x y : Z × Z) :
    LinearMap.toMatrix' (reader H F s) x y =
      ((if x=y then 1 else 0) + coeff H F s x * (if x.swap=y then 1 else 0))/2 := by
  simp [LinearMap.toMatrix'_apply,reader,exchangeOp]
  split_ifs <;> ring

theorem invariant {d : Z × Z → ℂ} (c : ∀ i j, H i = H j → d (i,j) = d (j,i)) :
    Commute (Matrix.diagonal d) (LinearMap.toMatrix' (reader H F s)) := by
  change _ * _ = _ * _
  ext ⟨i,j⟩ y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,cell]
  by_cases e : (i,j) = y
  · subst y;rw [mul_comm]
  by_cases k : (i,j).swap = y
  · subst y
    by_cases l : H i = H j
    · rw [c i j l]
      exact mul_comm ..
    simp [coeff,mark,l,show (i,j) ≠ (j,i) from e]
  simp [e,show (j,i) ≠ y from k]

theorem laws (H F : Z → ℝ) (s : ℝ) :
    let T := LinearMap.toMatrix' (reader H F s)
    Commute (Matrix.diagonal (fun p : Z × Z => (H p.1:ℂ))) T ∧
    Commute (Matrix.diagonal (fun p : Z × Z => (H p.2:ℂ))) T ∧
    ∀ d : Z → ℂ, Commute (Matrix.diagonal (tag d)) T :=
  ⟨invariant (fun _ _ h => congrArg Complex.ofReal h),
    invariant (fun _ _ h => congrArg Complex.ofReal h.symm),fun _ => invariant (fun _ _ _ => mul_comm ..)⟩

end ClockNetwork.ExchangeRead
