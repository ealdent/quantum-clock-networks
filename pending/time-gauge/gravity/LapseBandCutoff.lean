import LapseBandSignal
import Mathlib.Analysis.PSeries

/-! # A harmonic-squared obstruction uniform across cutoff-dependent spaces -/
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

def total (N : ℕ) := 15 * U s 0 + ∑ n ∈ range N, supply s n + 6 * ∑ n ∈ range N, V s n

theorem global_bound (N : ℕ) : 6 * (∑ n ∈ range N, cost s n) ≤ total s N := by
  have hp : 0 ≤ price N (U s N) :=
    div_nonneg (mul_nonneg (by have := r_pos N; positivity) (power_nonneg _)) (sq_nonneg _)
  unfold total cost
  rw [sum_add_distrib]
  linarith only [transport s N,hp]

theorem total_nonneg (N : ℕ) : 0 ≤ total s N :=
  (mul_nonneg (by norm_num) (sum_nonneg fun n _ => cost_nonneg s n)).trans (global_bound s N)

/-- No infinite series, fixed representation, sign of the spatial response,
contact law or exact locality are needed for this estimate. -/
theorem measured (N : ℕ) :
    3 * (∑ n ∈ range N, signal s n / r n)^2 ≤
      total s N * (∑ n ∈ range N, M s n) := by
  have h := mul_le_mul_of_nonneg_right (global_bound s N)
    (sum_nonneg (s:=range N) (f:=M s) fun n _ => power_nonneg _)
  linarith only [h,tests s N]

def harmonic (N : ℕ) := ∑ n ∈ range N, 1 / r n

theorem harmonic_diverges : Tendsto harmonic atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

def Lower (N : ℕ) (b : ℝ) := ∀ n < N, b ≤ signal s n

theorem finite {b : ℝ} (hb : 0 ≤ b) {N : ℕ} (hN : Lower s N b) :
    3 * (b * harmonic N)^2 ≤ total s N * (∑ n ∈ range N, M s n) := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hb ?_) ?_ 2) (by norm_num : (0:ℝ) ≤ 3)) (measured s N)
  · exact sum_nonneg fun n _ => one_div_nonneg.mpr (r_pos n).le
  · rw [harmonic,mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (hN n (mem_range.mp hn)) (r_pos n).le

theorem diverges {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N => 3 * (b * harmonic N)^2) atTop atTop :=
  ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (harmonic_diverges.const_mul_atTop hb)).const_mul_atTop
    (by norm_num)
#print axioms global_bound
#print axioms total_nonneg
#print axioms measured
#print axioms harmonic_diverges
#print axioms finite
#print axioms diverges

end ADM.LapseShell.Band
