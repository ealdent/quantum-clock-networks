import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.Positivity

/- Entrywise semigroup domination for a finite graph with operator weights.
   Apply after shifting both generators by the same multiple of the identity.
   The block type can be any real Banach algebra with norm-one unit. -/
open scoped Matrix.Norms.Operator
open NormedSpace

namespace InformationGraph
variable {V B : Type} [Fintype V] [DecidableEq V] [NormedRing B] [NormOneClass B]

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
theorem exp_entry (T : Matrix V V B) (i j : V) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (T ^ n) i j)
      (exp ℝ T i j) := by
  have hc : Continuous (Matrix.entryLinearMap ℝ B i j : Matrix V V B → B) := by
    change Continuous (fun A : Matrix V V B => A i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact (exp_series_hasSum_exp' T (𝕂 := ℝ)).map (Matrix.entryLinearMap ℝ B i j) hc

theorem domination (T : Matrix V V B) (K : Matrix V V ℝ)
    (h : ∀ i j, ‖T i j‖ ≤ K i j) (i j : V) :
    ‖exp ℝ T i j‖ ≤ exp ℝ K i j := by
  refine (exp_entry T i j).norm_le_of_bounded (exp_entry K i j) ?_
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (walks T K h n i j) (by positivity)

theorem trace_test (T : Matrix V V B) (K : Matrix V V ℝ)
    (h : ∀ i j, ‖T i j‖ ≤ K i j) (φ : V → B → ℝ)
    (bound : ∀ i b, φ i b ≤ ‖b‖) :
    (∑ i, φ i (exp ℝ T i i)) ≤ ∑ i, exp ℝ K i i :=
  Finset.sum_le_sum fun i _ => (bound i _).trans (domination T K h i i)

#print axioms walks
#print axioms exp_entry
#print axioms domination
#print axioms trace_test
end InformationGraph
