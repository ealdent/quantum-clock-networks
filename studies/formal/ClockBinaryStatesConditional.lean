import Formal.ClockBinaryStatesExpected

/-!
The probability of a wrong answer in each class separately
is a convex average. Uniform calibration bounds each of these
errors by the same tolerance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

variable (A : Plan H I)

def miss (b : Bool) :=
  if b then 1 - reply A (pooled L b) else reply A (pooled L b)

theorem conditional {b : Bool} (p : 0 < prior L b) :
    miss L A b = ∑ t, given L b t * A.wrong (vector L t) b := by
  rw [miss,lottery]
  cases b
  · rfl
  simp only [Plan.wrong,if_true,mul_sub,mul_one,sum_sub_distrib,normalized L p]

theorem yes_range (u : X → ℂ) (z : weight u = 1) :
    0 ≤ A.yes u ∧ A.yes u ≤ 1 := by
  have e (i : I) : 0 ≤ A.answer u i ∧ A.answer u i ≤ weight u := by
    letI := A.finite i
    exact (A.reader i).range u
  refine ⟨sum_nonneg fun i _ => mul_nonneg (A.nonneg i) (e i).1,?_⟩
  exact (sum_le_sum (s := univ) fun i _ =>
    mul_le_of_le_one_right (A.nonneg i) ((e i).2.trans_eq z)).trans_eq A.total

theorem miss_nn {b : Bool} (p : 0 < prior L b) : 0 ≤ miss L A b := by
  rw [conditional L A p]
  apply sum_nonneg
  intro t _
  by_cases h : given L b t = 0
  · simp [h]
  apply mul_nonneg (given_nn L b t)
  have r := yes_range A _ (legal L t (active L h).2)
  cases b
  · exact r.1
  exact sub_nonneg.mpr r.2

theorem miss_le (q : Sharp P) {ε : ℝ} (e : A.accurate P ε) {b : Bool}
    (p : 0 < prior L b) : miss L A b ≤ ε := by
  rw [conditional L A p]
  have m : ∑ t, given L b t * ε = ε := by rw [← sum_mul,normalized L p,one_mul]
  refine le_trans ?_ m.le
  apply sum_le_sum
  intro t _
  by_cases h : given L b t = 0
  · simp [h]
  apply mul_le_mul_of_nonneg_left _ (given_nn L b t)
  have u := legal L t (active L h).2
  have r := abs_le.mp (e (vector L t))
  rw [q.probability,label L q,(active L h).1,u,mul_one] at r
  cases b
  · simpa [weight] using r.2
  change 1 - A.yes (vector L t) ≤ ε
  simp only [if_true,u] at r
  linarith only [r.1]

end ClockNetwork.BinaryStates
