import Formal.ClockDateRiskSpectrum

/-!
The trace of the square root controls risk. In the region where the supports lose no dimensions, twice the trace difference is exactly a sum of squares.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

def deficit (A : Mat Z) := A.trace.re - (cfc Real.sqrt A).trace.re

theorem exact_sum (h : Family P) (p : loss (base P) < 1) :
    let a := (sum_pos h).isHermitian
    2 * deficit (base P) = ∑ i, (Real.sqrt (a.eigenvalues i)-mark (a.eigenvalues i))^2 := by
  let A := base P
  let a := (sum_pos h).isHermitian
  have t : A.trace.re = ∑ i, a.eigenvalues i := by
    simpa only [cfc_id ℝ _ a.isSelfAdjoint,id_eq] using sum_trace a id
  have b : (space A).trace.re = ∑ i, mark (a.eigenvalues i) := sum_trace a mark
  have e : 2 * deficit A = A.trace.re + (space A).trace.re - 2*(cfc Real.sqrt A).trace.re := by
    rw [independent h p,deficit]
    ring
  rw [show 2*deficit (base P) = _ from e,t,b,sum_trace a,← sum_add_distrib,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : a.eigenvalues i = 0
  · change _ = (Real.sqrt (a.eigenvalues i)-mark (a.eigenvalues i))^2
    simp [z,mark]
  change _ = (Real.sqrt (a.eigenvalues i)-mark (a.eigenvalues i))^2
  simp only [mark,if_neg z]
  have w : (Real.sqrt (a.eigenvalues i))^2 = a.eigenvalues i :=
    Real.sq_sqrt ((sum_pos h).eigenvalues_nonneg i)
  linarith

theorem one_root (v : 0 ≤ x) (y : ℝ) (t : x = 0 ∨ 1-y ≤ x ∧ x ≤ 1+y) :
    (1+Real.sqrt (1-y))^2 * (Real.sqrt x-mark x)^2 ≤ (x-mark x)^2 := by
  rcases t with rfl|b
  · simp [mark]
  by_cases z : x = 0
  · simp [z,mark]
  simp only [mark,if_neg z]
  calc
    _ ≤ (1+Real.sqrt x)^2 * (Real.sqrt x-1)^2 := by
      gcongr
      exact b.1
    _ = _ := by rw [← mul_pow,show (1+Real.sqrt x)*(Real.sqrt x-1)=x-1 by
                  linarith [Real.sq_sqrt v]]

theorem distance (h : Family P) (p : 0 ≤ η) (q : η < 1)
    (e : loss (base P) ≤ η^2) :
    (1+Real.sqrt (1-η))^2 * (2*deficit (base P)) ≤ loss (base P) := by
  have g : loss (base P) < 1 := e.trans_lt (by nlinarith)
  apply le_trans _ (range h)
  rw [exact_sum h g,deviation (sum_pos h).isHermitian,mul_sum]
  exact sum_le_sum fun i _ => one_root ((sum_pos h).eigenvalues_nonneg i) _ (eigen h p e i)

end ClockNetwork.DateRisk
