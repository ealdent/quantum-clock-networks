import SliceTileStrip

/-! # A telescoping bound for the variance at fixed spatial resolution -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- A single finite spatial resolution for all time pairs. -/
def radius (δ : ℝ) (n : ℕ) := max δ (size (n+1))

def cost (δ : ℝ) (n : ℕ) := size n / (radius δ n)^3

def reserve (δ : ℝ) (n : ℕ) := 12 / δ / (δ + size n)

variable {δ : ℝ}

theorem radius_pos (δ : ℝ) (n : ℕ) : 0 < radius δ n :=
  (size_pos _).trans_le (le_max_right _ _)

theorem radius_le (hd : δ ≤ 1) (n : ℕ) : radius δ n ≤ 1 :=
  max_le hd (size_le _)

theorem radius_small {p : ℤ × ℤ} {z : ℝ} (hp : share n p x y ≠ 0)
    (hz : max δ |x-y| < z) : radius δ n < z :=
  max_lt (max_lt_iff.mp hz).1 ((share_sep hp).trans (max_lt_iff.mp hz).2)

theorem cost_pos (δ : ℝ) (n : ℕ) : 0 < cost δ n :=
  div_pos (size_pos _) (pow_pos (radius_pos _ _) _)

theorem cost_step (hd : 0 < δ) (n : ℕ) :
    cost δ n ≤ reserve δ (n+1) - reserve δ n := by
  have hp := size_pos n
  have hr := radius_pos δ n
  have ha : δ ≤ radius δ n := le_max_left _ _
  have hb : size n/2 ≤ radius δ n := (size_succ n).symm.le.trans (le_max_right _ _)
  have h₁ : δ+size n/2 ≤ 2*radius δ n := by linarith
  have h₂ : δ+size n ≤ 3*radius δ n := by linarith
  calc
    _ = 6*size n / (radius δ n * (2*radius δ n) * (3*radius δ n)) := by
      unfold cost
      field_simp
      ring
    _ ≤ 6*size n / (δ * (δ+size n/2) * (δ+size n)) := by gcongr
    _ = _ := by
      rw [reserve,reserve,size_succ]
      field_simp
      ring

theorem cost_partial (hd : 0 < δ) (n : ℕ) : ∑ i ∈ Finset.range n, cost δ i ≤ 12/δ^2 := by
  apply le_trans (Finset.sum_le_sum fun i _ => cost_step hd i)
  rw [Finset.sum_range_sub]
  have h := size_pos n
  apply le_trans (sub_le_self _ (show 0 ≤ reserve δ 0 by
    have := size_pos 0
    unfold reserve
    positivity))
  rw [reserve,sq,div_mul_eq_div_div]
  gcongr
  exact le_add_of_nonneg_right h.le

theorem cost_summable (hd : 0 < δ) : Summable (cost δ) :=
  summable_of_sum_range_le (fun i => (cost_pos _ i).le) (cost_partial hd)

theorem cost_bound (hd : 0 < δ) : ∑' i, cost δ i ≤ 12/δ^2 :=
  Real.tsum_le_of_sum_range_le (fun i => (cost_pos _ i).le) (cost_partial hd)
#print axioms radius_pos
#print axioms radius_le
#print axioms radius_small
#print axioms cost_pos
#print axioms cost_step
#print axioms cost_partial
#print axioms cost_summable
#print axioms cost_bound

end Mesh

end ADM.Slice
