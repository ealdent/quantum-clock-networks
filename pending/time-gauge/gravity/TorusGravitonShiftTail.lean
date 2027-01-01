import TorusGravitonShiftTable

/-! # An exact geometric tail and a stable finite-entry residual -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (End neutral vacuum Space)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 650000
variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {ε : ℝ}

def geometric (z : ℂ) (n m : ℕ) := ((1-‖z‖^2 : ℝ):ℂ) * conj z ^ n * z ^ m

theorem geometric_diag (z : ℂ) (n : ℕ) :
    geometric z n n = (((1-‖z‖^2)*‖z‖^(2*n) : ℝ):ℂ) := by
  rw [geometric,mul_assoc,← mul_pow,Complex.conj_mul',pow_mul,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_pow]

theorem geometric_adjacent (z : ℂ) (n : ℕ) :
    conj z * geometric z n (n+1) = geometric z (n+1) (n+1) := by
  rw [geometric,geometric,pow_succ (conj z)]
  ring

theorem geometric_row (z : ℂ) (n : ℕ) :
    rowCost z (geometric z (n+1) (n+1)) (geometric z n (n+1)) =
      ‖z‖^(2*(n+1)+2) - ‖z‖^(2*n+2) := by
  rw [rowCost,geometric_adjacent,geometric_diag,Complex.ofReal_re,
    pow_add,show 2*(n+1) = 2*n+2 by omega]
  ring

theorem geometric_tail (z : ℂ) (N : ℕ) : shiftCost z N (geometric z) = ‖z‖^(2*N+2) := by
  induction N with
  | zero => simp [shiftCost]
  | succ N ih =>
    rw [shiftCost] at ih
    rw [shiftCost,Finset.sum_range_succ,← add_assoc,ih,geometric_row]
    ring

theorem shiftCost_error (z : ℂ) {r q : ℕ → ℕ → ℂ}
    (h : ∀ n : ℕ, n < N →
      ‖r (n+1) (n+1) - q (n+1) (n+1)‖ ≤ ε ∧ ‖r n (n+1) - q n (n+1)‖ ≤ ε) :
    |shiftCost z N r - shiftCost z N q| ≤ (N:ℝ) * ((1+2*‖z‖)*ε) := by
  rw [shiftCost,shiftCost,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : ∑ _ ∈ Finset.range N, ((1+2*‖z‖)*ε) = (N:ℝ)*((1+2*‖z‖)*ε) := by simp
  rw [← he]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hd,ho⟩ := h n (Finset.mem_range.mp hn)
  exact rowCost_error hd ho

#print axioms geometric_diag
#print axioms geometric_adjacent
#print axioms geometric_row
#print axioms geometric_tail
#print axioms shiftCost_error

end ADM.Quantum.Osgood.Pair
