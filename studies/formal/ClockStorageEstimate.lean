import Formal.ClockStorageCrossing

/-!
Use a single Cauchy bound for the matrix element of the detector
error against a selected part of the reference.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Selection Witness
variable {P : Operator X} {r : Reference Y} (B : Reservoir.Basis r.law I)
variable {T : Operator (X × Y)} {ε : ℝ} (l : 0 ≤ ε) (b : Sharp P)
variable (e : Effect T) (a : accurate P r T ε)
include l b e a
theorem cost (u v : X → ℂ) (A : Set ℝ) (x : ℝ) :
    ‖dot (product u (slice r B A x)) (defect P r T v)‖ ≤
      Real.sqrt (weight u * weight v) * Real.sqrt ε := by
  have h := Readout.cauchy (product u (slice r B A x)) (defect P r T v)
  rw [mass_product,probability] at h
  have m := mul_le_of_le_one_right (weight_nn u) ((law r B).below A x)
  have g := h.trans (mul_le_mul m (squared b e a v) (weight_nn _) (weight_nn _))
  rw [Complex.normSq_eq_norm_sq] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (weight_nn _) (weight_nn _)),Real.sq_sqrt l]
  exact g.trans_eq (by ring)

theorem other_cost (u v : X → ℂ) (A : Set ℝ) (y : ℝ) :
    ‖dot (defect P r T u) (product v (slice r B A y))‖ ≤
      Real.sqrt (weight u * weight v) * Real.sqrt ε := by
  rw [← dual,Complex.norm_conj,mul_comm (weight u)]
  exact cost B l b e a v u A y

end ClockNetwork.Storage
