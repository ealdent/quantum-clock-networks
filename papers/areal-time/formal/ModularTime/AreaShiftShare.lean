import ModularTime.AreaShiftRate

/-! For any fixed share less than one the positive part becomes inactive.
This separates the matrix error from the difference of two reciprocal prices. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology

def speed (x q : ℝ) := x*π/q
def budget (c q : ℝ) := π/(q+c)

variable {q x c : ℝ} {D : ℕ → ℝ → ℝ} {δ : ℕ → ℝ}

theorem leading_share (hx : x ∈ Ico (0:ℝ) 1) (hq : 0 < q)
    (hl : x/(1-x) ≤ q) : leading q (speed x q) + speed x q = budget (correction x) q := by
  have ht : x*correction x ≤ x := mul_le_of_le_one_right hx.1
    (correction_range (Ico_subset_Icc_self hx)).2
  have hp := (correction_range (Ico_subset_Icc_self hx)).1
  have hr := (div_le_iff₀ (sub_pos.mpr hx.2)).mp hl
  have hu : speed x q ≤ budget (correction x) q := by
    unfold speed budget
    field_simp
    linarith only [hr,ht]
  unfold leading
  rw [show q*speed x q/π=x by unfold speed; field_simp,min_eq_left hx.2.le]
  unfold budget at hu ⊢
  rw [max_eq_right (sub_nonneg.mpr hu),sub_add_cancel]

theorem budget_difference (a c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(budget a n-budget c n)) atTop (𝓝 (π*(c-a))) := by
  have hh := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ha := (hh.const_div_atTop a).const_add 1
  have hc := (hh.const_div_atTop c).const_add 1
  have ht := (tendsto_const_nhds (x:=π*(c-a))).div (ha.mul hc) (by norm_num)
  simp only [add_zero,mul_one,div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_gt_atTop (-a)),
    hh.eventually (eventually_gt_atTop (-c))] with n hn hua huc
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)+a := by linarith
  have h2 : 0 < (n:ℝ)+c := by linarith
  simp only [Pi.div_apply,budget]
  rw [show 1+a/n=((n:ℝ)+a)/n by field_simp,show 1+c/n=((n:ℝ)+c)/n by field_simp]
  field_simp
  ring

theorem Spectral.negligible (h : Spectral D δ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(price (D n) n (speed x n)-leading n (speed x n)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [h.uniform (half_pos he)] with n hn
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact (hn _ (show 0 ≤ speed x n by unfold speed; positivity)).trans_lt (half_lt_self he)

end ModularTime.Gowdy.HistoryReader.Shift
