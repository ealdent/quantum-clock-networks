import Formal.ClockProgramGrid

/-!
Squared-error control implies a fixed success probability on the grid.
Only the ideal estimator has to satisfy the mean squared error bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
variable {ν n m : ℕ} {δ : ℝ}

theorem markov (h : 0 < δ) (x : Fin ν → ℝ) (y : J → Fin ν → ℝ) (p : J → ℝ)
    (q : ∀ j, 0 ≤ p j) (t : ∑ j, p j = 1)
    (mse : ∑ j, p j * loss x (y j) ≤ (δ/2)^2/4) :
    3/4 ≤ mass (fun j => near δ x (y j)) p := by
  let r := (δ/2)^2
  have one (j : J) : (p j - (if near δ x (y j) then p j else 0)) * r ≤
      p j * loss x (y j) := by
    split
    · rw [sub_self,zero_mul]
      exact mul_nonneg (q _) (sum_nonneg fun _ _ => sq_nonneg _)
    next f =>
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (missed f h) (q _)
  have a := (sum_le_sum fun j (_ : j ∈ univ) => one j).trans mse
  rw [← sum_mul,sum_sub_distrib,t] at a
  have g : 0 < r := by dsimp [r]; positivity
  apply le_of_mul_le_mul_right _ g
  change (1 - mass (fun j => near δ x (y j)) p) * r ≤ r/4 at a
  linarith

theorem spacing {K C : ℝ} (m : ℕ) (hm : 0 < m) (k : 16*C ≤ K^2) :
    C / (m:ℝ)^2 ≤ (K/m/2)^2 / 4 := by
  have t : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  linarith

end ClockNetwork.ProgramPacking
