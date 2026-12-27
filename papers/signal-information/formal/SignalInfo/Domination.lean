import SignalInfo.Imports

/-!
# Block-Operator Semigroup Domination on Finite Graphs

Entrywise semigroup domination for a finite graph with operator weights in any
real Banach algebra with norm-one identity. Apply after shifting both generators
by the same scalar multiple of the identity so that every scalar entry of `K`
is nonnegative.
-/

open scoped Matrix.Norms.Operator
open NormedSpace

namespace SignalInfo.BlockDomination

variable {V B : Type} [Fintype V] [DecidableEq V] [NormedRing B] [NormOneClass B]

/-- Entrywise norm bound on finite matrix powers by walk domination. -/
theorem walks (T : Matrix V V B) (K : Matrix V V ℝ)
    (h : ∀ i j, ‖T i j‖ ≤ K i j) (n : ℕ) (i j : V) :
    ‖(T ^ n) i j‖ ≤ (K ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum ?_
    intro k _
    exact (norm_mul_le _ _).trans (mul_le_mul (ih i k) (h k j)
      (norm_nonneg _) ((norm_nonneg _).trans (ih i k)))

variable [NormedAlgebra ℝ B] [CompleteSpace B]

omit [NormOneClass B] in
/-- Entrywise convergence of the matrix exponential power series. -/
theorem exp_entry (T : Matrix V V B) (i j : V) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (T ^ n) i j)
      (exp ℝ T i j) := by
  have hc : Continuous (Matrix.entryLinearMap ℝ B i j : Matrix V V B → B) := by
    change Continuous (fun A : Matrix V V B => A i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact (exp_series_hasSum_exp' T (𝕂 := ℝ)).map (Matrix.entryLinearMap ℝ B i j) hc

/-- Entrywise operator-norm domination of a block matrix exponential by a real scalar exponential. -/
theorem domination (T : Matrix V V B) (K : Matrix V V ℝ)
    (h : ∀ i j, ‖T i j‖ ≤ K i j) (i j : V) :
    ‖exp ℝ T i j‖ ≤ exp ℝ K i j := by
  refine (exp_entry T i j).norm_le_of_bounded (exp_entry K i j) ?_
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (walks T K h n i j) (by positivity)

/-- Trace domination test for arbitrary diagonal functionals bounded by the operator norm. -/
theorem trace_test (T : Matrix V V B) (K : Matrix V V ℝ)
    (h : ∀ i j, ‖T i j‖ ≤ K i j) (φ : V → B → ℝ)
    (bound : ∀ i b, φ i b ≤ ‖b‖) :
    (∑ i, φ i (exp ℝ T i i)) ≤ ∑ i, exp ℝ K i i :=
  Finset.sum_le_sum fun i _ => (bound i _).trans (domination T K h i i)

end SignalInfo.BlockDomination
