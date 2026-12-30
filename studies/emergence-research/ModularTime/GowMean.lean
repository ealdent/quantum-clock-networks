import ModularTime.GowRead

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
/-- The logarithmic average also works when the rescaled sequence has
spikes and no ordinary limit. -/
def weight (N : ℕ) := ∑ i ∈ Finset.range N, tick i

def average (f : ℕ → ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, tick i*f i)/weight N

theorem weight_infinite : Tendsto weight atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => (tick_pos n).le)).mp no_tick

variable {f g : ℕ → ℝ} {c ε : ℝ}

def overshoot (f : ℕ → ℝ) (c ε : ℝ) (i : ℕ) :=
  max (tick i*(|f i-c|-ε/2)) 0

theorem summable_overshoot (p : 0 < ε)
    (d : Summable (fun i => tick i*(f i-g i)^2)) (l : Tendsto g atTop (𝓝 c)) :
    Summable (overshoot f c ε) := by
  apply Summable.of_norm_bounded_eventually_nat (d.mul_left ε⁻¹)
  filter_upwards [Metric.tendsto_nhds.mp l (ε/4) (by positivity)] with i b
  have j := tick_pos i
  have a : |f i-c| ≤ |f i-g i|+|g i-c| := abs_sub_le _ _ _
  rw [Real.dist_eq] at b
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (by positivity)
  rw [mul_left_comm ε⁻¹]
  apply mul_le_mul_of_nonneg_left _ j.le
  rw [le_inv_mul_iff₀ p]
  have k := mul_le_mul_of_nonneg_left a p.le
  nlinarith only [k,mul_lt_mul_of_pos_left b p,sq_nonneg (|f i-g i|-ε/2),
    sq_abs (f i-g i)]

theorem average_limit (d : Summable (fun i => tick i*(f i-g i)^2))
    (l : Tendsto g atTop (𝓝 c)) : Tendsto (average f) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have r := summable_overshoot p d l
  let S := ∑' i, overshoot f c ε i
  filter_upwards [weight_infinite.eventually (eventually_gt_atTop 0),
    weight_infinite.eventually (eventually_gt_atTop (S/(ε/2)))] with N u v
  rw [Real.dist_eq,average,div_sub' u.ne',mul_comm (weight N) c,abs_div,abs_of_pos u,div_lt_iff₀ u]
  have j := (div_lt_iff₀ (half_pos p)).mp v
  have w : (∑ i ∈ Finset.range N, overshoot f c ε i) ≤ S :=
    r.sum_le_tsum _ (fun _ _ => le_max_right _ _)
  have k : |(∑ i ∈ Finset.range N, tick i*f i)-c*weight N| ≤
      (∑ i ∈ Finset.range N, overshoot f c ε i)+weight N*(ε/2) := by
    unfold weight
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm c,← mul_sub,abs_mul,abs_of_pos (tick_pos i)]
    apply sub_le_iff_le_add.mp
    rw [← mul_sub]
    exact le_max_left _ _
  linarith only [w,k,j]
end ModularTime.Gowdy

