import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Estimator
open Finset

def avg (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, x i) / n

theorem balance (x : ℕ → ℝ) (n : ℕ) :
    n * avg x n = ∑ i ∈ range n, x i := by
  cases n with
  | zero => simp
  | succ k => rw [avg,mul_div_cancel₀ _ (by positivity)]

theorem average_step (x : ℕ → ℝ) (n : ℕ) :
    2 * x n * avg x (n+1) =
      ((n:ℝ)+2) * avg x (n+1)^2 - n * avg x n ^ 2 +
        n * (avg x (n+1) - avg x n)^2 := by
  have a := balance x (n+1)
  rw [sum_range_succ,← balance,Nat.cast_add,Nat.cast_one] at a
  linear_combination -2 * avg x (n+1) * a

theorem hardy_remainder (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, avg x (i+1)^2) + 2*n*avg x n ^2 ≤
       4 * ∑ i ∈ range n, x i^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    linarith [average_step x n,sq_nonneg (2*x n - avg x (n+1)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (avg x (n+1)-avg x n))]

/-- The finite Hardy inequality on initial segments, including zero. -/
theorem hardy (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, avg x (i+1)^2 ≤ 4 * ∑ i ∈ range n, x i^2 :=
  (le_add_of_nonneg_right (by positivity)).trans (hardy_remainder x n)

def diag (x c : ℕ → ℂ) (d n : ℕ) :=
  c n * conj (c (n+d)) * ∑ i ∈ range (n+1), x i * conj (x (i+d))

def products (x : ℕ → ℂ) (d i : ℕ) := ‖x i‖ * ‖x (i+d)‖

variable {c : ℕ → ℂ}

/-- Ordered diagonals of a weighted triangular convolution times its adjoint. -/
theorem diag_entry (a : ∀ n : ℕ, ‖c n‖^2 * (n+1:ℝ) ≤ 1)
    (x : ℕ → ℂ) (d n : ℕ) :
    ‖diag x c d n‖ ≤ avg (products x d) (n+1) := by
  have z : ‖c n‖ * ‖c (n+d)‖ * (n+1:ℝ) ≤ 1 := by
    have p := a (n+d)
    rw [Nat.cast_add] at p
    linarith [a n,mul_nonneg (sq_nonneg ‖c (n+d)‖) (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (sq_nonneg (‖c n‖-‖c (n+d)‖))
        (show (0:ℝ) ≤ n+1 by positivity)]
  rw [diag,norm_mul,norm_mul,Complex.norm_conj,avg,Nat.cast_succ,
    le_div_iff₀ (by positivity),mul_right_comm]
  apply (mul_le_of_le_one_left (norm_nonneg _) z).trans
  simpa only [norm_mul,Complex.norm_conj,products] using
    norm_sum_le (range (n+1)) (fun i => x i * conj (x (i+d)))

theorem diag_sum (a : ∀ n : ℕ, ‖c n‖^2 * (n+1:ℝ) ≤ 1)
    (x : ℕ → ℂ) (d n : ℕ) :
    ∑ i ∈ range n, ‖diag x c d i‖^2 ≤ 4 * ∑ i ∈ range n, products x d i^2 := by
  refine le_trans ?_ (hardy (products x d) n)
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (diag_entry a x d i) 2

end ModularTime.Comparison.Estimator
end
