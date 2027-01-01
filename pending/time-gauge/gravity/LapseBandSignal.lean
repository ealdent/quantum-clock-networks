import LapseBandFlux

/-! # A quadratic bound on the observed double commutator -/
noncomputable section
namespace ADM.LapseShell.Band
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Finset
set_option maxRecDepth 3400
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (s : Array 1 E)

def signal (n : ℕ) :=
  |pairing (s.unit (ray n) - s.back (ray n)) (s.mark (ray n))|

theorem signal_nonneg (n : ℕ) : 0 ≤ signal s n := abs_nonneg _

def cost (n : ℕ) := U s n / r n ^ 2 + V s n

omit [InnerProductSpace ℂ E] in
theorem cost_nonneg (n : ℕ) : 0 ≤ cost s n :=
  add_nonneg (div_nonneg (power_nonneg _) (sq_nonneg _)) (power_nonneg _)

theorem measure_one (n : ℕ) :
    signal s n / r n ≤ Real.sqrt (2 * cost s n) * Real.sqrt (M s n) := by
  have h := r_ge n
  have hp := r_pos n
  have hx : 0 ≤ M s n := power_nonneg _
  have hc := cost_nonneg s n
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hx,signal,sq_abs]
  have hh := (pair_sq (s.unit (ray n)-s.back (ray n)) (s.mark (ray n))).trans
    (mul_le_mul_of_nonneg_right (power_sub _ _) hx)
  rw [div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  change 2*(U s n + V s n) * M s n ≤ _
  rw [cost,mul_right_comm _ (M s n)]
  refine mul_le_mul_of_nonneg_right ?_ hx
  have ha : V s n ≤ V s n * r n ^ 2 :=
    le_mul_of_one_le_right (power_nonneg _) (one_le_pow₀ h)
  rw [mul_assoc 2,add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [ha]

theorem tests (N : ℕ) :
    (∑ n ∈ range N, signal s n / r n)^2 ≤
      (2 * ∑ n ∈ range N, cost s n) * (∑ n ∈ range N, M s n) := by
  have hn (n : ℕ) : 0 ≤ signal s n / r n :=
    div_nonneg (signal_nonneg s n) (r_pos n).le
  have hc (n : ℕ) : 0 ≤ 2 * cost s n := mul_nonneg (by norm_num) (cost_nonneg s n)
  have hm (n : ℕ) : 0 ≤ M s n := power_nonneg _
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun n => Real.sqrt (2 * cost s n))
    (fun n => Real.sqrt (M s n))
  simp only [Real.sq_sqrt (hc _),Real.sq_sqrt (hm _),← Finset.mul_sum] at h
  exact le_trans (pow_le_pow_left₀ (sum_nonneg fun n _ => hn n)
    (sum_le_sum fun n _ => measure_one s n) 2) h
#print axioms signal_nonneg
#print axioms cost_nonneg
#print axioms measure_one
#print axioms tests

end ADM.LapseShell.Band
