import ClockFlow.HiddenCell
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Long runs of distances are tested together. Cesaro averages
turn the oscillatory terms of a single law into exact moment data. -/
noncomputable section
namespace ClockFlow.Sustained
open Real Filter Topology Finset

def avg (f : ℕ → ℝ) (n : ℕ) := (∑ j ∈ range n, f j) / n

variable {f g : ℕ → ℝ} {x y c : ℝ}

theorem avg_add (f g : ℕ → ℝ) :
    avg (fun n => f n+g n) = fun m => avg f m + avg g m := by
  funext m
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub (f g : ℕ → ℝ) :
    avg (fun n => f n-g n) = fun m => avg f m - avg g m := by
  funext m
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_scale (c : ℝ) (f : ℕ → ℝ) :
    avg (fun n => c*f n) = fun m => c*avg f m := by
  funext m
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_const (x : ℝ) : Tendsto (avg (fun _ => x)) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ p.ne']

theorem avg_mono (k : ∀ n, f n ≤ g n) (n : ℕ) : avg f n ≤ avg g n :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => k i) (Nat.cast_nonneg _)

theorem avg_bound (p : 0 ≤ c) (h : ∀ n, |f n| ≤ c) (n : ℕ) : |avg f n| ≤ c := by
  by_cases z : n = 0
  · simpa [z,avg] using p
  have w : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero z
  rw [avg,abs_div,abs_of_pos w,div_le_iff₀ w]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using sum_le_sum (s := range n) (fun i _ => h i)

theorem avg_zero (h : Tendsto f atTop (𝓝 0)) : Tendsto (avg f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at *
  intro ε he
  obtain ⟨k,hk⟩ := h (ε/2) (half_pos he)
  let C := |∑ i ∈ range k, f i|
  have p : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨j,hj⟩ := eventually_atTop.1 (p.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨k+j+1,fun n hn => ?_⟩
  have w : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := (div_lt_iff₀ w).mp (hj n (by omega))
  rw [Real.dist_eq,sub_zero,avg,abs_div,abs_of_pos w,div_lt_iff₀ w]
  have b : |∑ i ∈ range (n-k), f (k+i)| ≤ (n:ℝ)*(ε/2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have t : ∀ i, |f (k+i)| ≤ ε/2 := by
      intro i
      simpa [Real.dist_eq] using (hk (k+i) (by omega)).le
    apply (sum_le_sum (s := range (n-k)) fun i _ => t i).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) (half_pos he).le
  have d := sum_range_add f k (n-k)
  rw [Nat.add_sub_of_le (by omega : k ≤ n)] at d
  rw [d]
  apply (abs_add_le _ _).trans_lt
  unfold C at a
  linarith

theorem avg_limit (h : Tendsto f atTop (𝓝 x)) : Tendsto (avg f) atTop (𝓝 x) := by
  have w := avg_zero (show Tendsto (fun n => f n-x) atTop (𝓝 0) by
    simpa using h.sub_const x)
  rw [avg_sub f (fun _ => x)] at w
  simpa using w.add (avg_const x)

theorem bounded_over (k : ∀ n, |f n| ≤ c) :
    Tendsto (fun n : ℕ => f n/n) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => c/n)
  · intro n
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_div_of_nonneg_right (k n) (Nat.cast_nonneg _)
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end ClockFlow.Sustained
