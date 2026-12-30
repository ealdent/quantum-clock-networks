import ModularTime.HardyEdge

open Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Estimator
open Finset

/-- Each positive row difference occurs in both triangles of a square. -/
def multiplicity (d : ℕ) : ℝ := if d = 0 then 1 else 2

theorem by_column (p : ℕ → ℝ) (n i : ℕ) :
    ∑ d ∈ range (n-i), multiplicity d * (p i * p (i+d)) =
      ∑ j ∈ range n, if i ≤ j then multiplicity (j-i)*(p i * p j) else 0 := by
  rw [← sum_filter]
  have e : (range n).filter (fun j => i ≤ j) = Finset.Ico i n := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico,and_comm]
  rw [e,sum_Ico_eq_sum_range]
  simp

theorem sum_offsets (g : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ range n, ∑ i ∈ range (n-d), g i d =
      ∑ i ∈ range n, ∑ d ∈ range (n-i), g i d := by
  have e (x : ℕ) : range (n-x) = (range n).filter (fun y => x+y < n) := by
    ext i
    simp only [mem_range,mem_filter]
    omega
  simp only [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
  rw [Nat.add_comm d i]

theorem squares (p : ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ range n, multiplicity d * (∑ i ∈ range (n-d), p i * p (i+d)) =
        (∑ i ∈ range n, p i)^2 := by
  let f := fun i j : ℕ => if i ≤ j then multiplicity (j-i)*(p i * p j) else 0
  have e (i j : ℕ) : f i j + f j i = 2 * (p i * p j) := by
    unfold f multiplicity
    split_ifs <;> first | omega | ring1
  simp only [mul_sum]
  rw [sum_offsets (fun i d => multiplicity d*(p i * p (i+d)))]
  simp_rw [by_column]
  change ∑ i ∈ range n, ∑ j ∈ range n, f i j = _
  have t : ∑ i ∈ range n, ∑ j ∈ range n, (f i j+f j i) =
      2 * (∑ i ∈ range n, p i)^2 := by
    simp only [e,←mul_sum,←sum_mul,sq]
  rw [show ∑ i ∈ range n, ∑ j ∈ range n, (f i j+f j i) =
      ∑ i ∈ range n, ∑ j ∈ range n, f i j +
      ∑ i ∈ range n, ∑ j ∈ range n, f j i by simp only [sum_add_distrib]] at t
  rw [sum_comm (f := fun i j => f j i)] at t
  linarith

/-- Dimension-free squared Hilbert-Schmidt bound. The sum uses exactly
the diagonals of the Gram matrix of the convolution rows. -/
theorem triangular {c : ℕ → ℂ} (a : ∀ n : ℕ, ‖c n‖^2 * (n+1:ℝ) ≤ 1)
    (x : ℕ → ℂ) (n : ℕ) :
    ∑ d ∈ range n, multiplicity d * (∑ i ∈ range (n-d), ‖diag x c d i‖^2) ≤
        4 * (∑ i ∈ range n, ‖x i‖^2)^2 := by
  rw [←squares (fun i => ‖x i‖^2),mul_sum]
  apply sum_le_sum
  intro d _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [products,mul_pow] using diag_sum a x d (n-d)) (by unfold multiplicity;split <;> norm_num)

end ModularTime.Comparison.Estimator
end
