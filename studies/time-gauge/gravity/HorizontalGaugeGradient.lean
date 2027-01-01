import HorizontalGaugeSingular

/-! # Cost of differentiating each finite angular statistic

The test at scale j uses only 2^j normalized differences. Its
derivative is small in every square-summable difference direction
uniformly over the values of the measured field. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular
namespace Tail

def sensor (j : ℕ) (a : ℕ → ℝ) := 1 / (1 + stat a j)

def change (j : ℕ) (a b : ℕ → ℝ) : ℝ :=
  -(2 * avg (fun n => a n * b n) j) / (1 + stat a j)^2

theorem stat_nonneg (a : ℕ → ℝ) (j : ℕ) : 0 ≤ stat a j := by
  unfold stat avg
  positivity

theorem sensor_bound (j : ℕ) (a : ℕ → ℝ) : 0 < sensor j a ∧ sensor j a ≤ 1 := by
  have h := stat_nonneg a j
  exact ⟨one_div_pos.mpr (by positivity), (div_le_one (by positivity : 0 < 1 + stat a j)).mpr (by linarith)⟩

theorem sensor_deriv {A : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (h : ∀ i, HasDerivAt (A i) (b i) 0) (j : ℕ) :
    HasDerivAt (fun t => sensor j fun i => A i t)
      (change j (fun i => A i 0) b) 0 := by
  have h0 := stat_nonneg (fun i => A i 0) j
  have ha (i : ℕ) : HasDerivAt (fun t => A i t ^ 2) (2 * (A i 0 * b i)) 0 := by
    simpa [Pi.pow_def,mul_assoc] using (h i).pow 2
  have hs : HasDerivAt (fun t => stat (fun i => A i t) j)
      (2 * avg (fun i => A i 0 * b i) j) 0 := by
    have hv := (HasDerivAt.fun_sum (u:=Finset.range (2^j)) fun i _ => ha i).const_mul
      ((↑(2^j:ℕ) : ℝ)⁻¹)
    rw [← Finset.mul_sum,mul_left_comm] at hv
    exact hv
  have ht := (hs.const_add 1).inv (by dsimp; positivity)
  simpa only [sensor,change,one_div] using ht

theorem change_bound (a b : ℕ → ℝ) (j : ℕ) : (change j a b)^2 ≤ stat b j := by
  have ha := stat_nonneg a j
  have hb := stat_nonneg b j
  have hc : (avg (fun n => a n * b n) j)^2 ≤ stat a j * stat b j := by
    unfold avg stat
    unfold avg
    rw [mul_pow,mul_mul_mul_comm _ _ _ (∑ i ∈ Finset.range (2^j), b i^2),← pow_two]
    exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
  have hd : 4 * stat a j ≤ ((1 + stat a j)^2)^2 := by
    have h1 : 4 * stat a j ≤ (1 + stat a j)^2 := by nlinarith [sq_nonneg (1-stat a j)]
    exact h1.trans (le_self_pow₀ (by nlinarith) (by decide))
  rw [change,div_pow,neg_sq,mul_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 2^2 * (stat a j * stat b j) := mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = 4 * stat a j * stat b j := by ring
    _ ≤ _ := by rw [mul_comm (stat b j)]; exact mul_le_mul_of_nonneg_right hd hb

theorem change_rate (a b : ℕ → ℝ) (h : Summable (fun n => (b n)^2)) (j : ℕ) :
    |change j a b| ≤ Real.sqrt (∑' n, b n ^ 2) * (1 / Real.sqrt 2)^j := by
  rw [← Real.sqrt_sq_eq_abs]
  have he := (change_bound a b j).trans (mul_le_mul_of_nonneg_left
    (h.sum_le_tsum (Finset.range (2^j)) (fun i _ => sq_nonneg _))
    (by positivity : (0:ℝ) ≤ (↑(2^j:ℕ) : ℝ)⁻¹))
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [Real.sqrt_mul (by positivity),Real.sqrt_inv,mul_comm]
  push_cast
  rw [one_div,inv_pow,show Real.sqrt ((2:ℝ)^j) = Real.sqrt 2 ^ j from by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 ^ j),
      ← pow_mul,mul_comm j 2,pow_mul,Real.sq_sqrt (by norm_num)]]

#print axioms sensor_deriv
#print axioms change_bound
#print axioms change_rate
end Tail
end ADM.MovingGauge.Horizontal
