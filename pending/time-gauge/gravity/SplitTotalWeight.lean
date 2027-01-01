import SplitMomentVariance
import SplitTotalPower

/-! # Uniform size and square sums of the actual lapse weights -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

def weight (f : R) (j : ℕ) (x : Site (W.index j)) : ℂ :=
  (Real.sqrt (count (W.index j)):ℂ)⁻¹ * (sample (W.index j) f x:ℂ)

theorem A_weighted (f : R) (j : ℕ) :
    A f j = ∑ x, weight f j x • cell j x := by
  unfold A
  simp only [smul_sum,smul_smul,weight]

theorem weight_square (f : R) (j : ℕ) :
    ∑ x, weight f j x ^ 2 = (avg2 f j:ℂ) := by
  simp only [weight,mul_pow,inv_pow,←Complex.ofReal_pow, Real.sq_sqrt (count_pos _).le,
    ←mul_sum,avg2_eq]

theorem weight_bound (f : R) {M : ℝ} (h : ∀ n (x : Site n), |sample n f x| ≤ M)
    (j : ℕ) (x : Site (W.index j)) :
    ‖weight f j x‖ ≤ M / Real.sqrt (count (W.index j)) := by
  rw [weight,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.sqrt_nonneg _),Complex.norm_real,Real.norm_eq_abs,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

theorem weight_budget (f : R) {M : ℝ} (h : ∀ n (x : Site n), |sample n f x| ≤ M)
    (j : ℕ) : ∑ x, ‖weight f j x‖^2 ≤ M^2 := by
  apply le_trans (sum_le_sum (s:=univ) fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (weight_bound f h j x) 2)
  rw [sum_const,card_univ,nsmul_eq_mul,card_site,div_pow,Real.sq_sqrt (count_pos _).le]
  have hp := count_pos (W.index j)
  exact le_of_eq (by field_simp)

#print axioms A_weighted
#print axioms weight_square
#print axioms weight_bound
#print axioms weight_budget

end ADM.Split.Moment
