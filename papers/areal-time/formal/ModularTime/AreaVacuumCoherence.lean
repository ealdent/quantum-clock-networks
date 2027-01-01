import ModularTime.AreaVacuumPacking

/-! A restriction on every adjacent overlap caps each separation in
the coordinate of unit information. Edges with larger errors may be
charged separately, so a mean excitation hypothesis suffices. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real Finset
set_option maxHeartbeats 1200000

def metric := π/32
def ceiling (r : ℝ) := √(2*rate*(-log r)/metric)
def vacuum (d : ℝ) := exp (-(metric*d^2)/(2*rate))

theorem metric_pos : 0 < metric := by unfold metric; positivity

theorem vacuum_pos (d : ℝ) : 0 < vacuum d := exp_pos _

theorem scaled_angle {r d : ℝ} (hr : 0 < r) (hb : r ≤ 1) (hd : 0 ≤ d) :
    r ≤ vacuum d ↔ d ≤ ceiling r := by
  have hp := metric_pos
  have hq := metric_comparison.1
  constructor
  · intro h
    have hh := Real.log_le_log hr h
    rw [vacuum,Real.log_exp,le_div_iff₀ (by positivity)] at hh
    have hu : d^2 ≤ 2*rate*(-log r)/metric :=
      (le_div_iff₀ hp).mpr (by linarith only [hh])
    exact (Real.le_sqrt hd ((sq_nonneg _).trans hu)).mpr hu
  · intro h
    have hv : 0 ≤ 2*rate*(-log r)/metric := div_nonneg
      (mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hr.le hb))) hp.le
    rw [← Real.log_le_log_iff hr (vacuum_pos d),vacuum,Real.log_exp,
      le_div_iff₀ (by positivity)]
    have hh := (le_div_iff₀ hp).mp ((Real.le_sqrt hd hv).mp h)
    linarith only [hh]

theorem many_marks {P : ℕ → ℕ → ℝ} {d e : ℕ → ℝ} {n : ℕ} {r h : ℝ}
    (hh : 0 ≤ h)
    (hrow : ∑ j ∈ range (n+1), P n j ≤ 1)
    (hd : ∀ i < n, 0 ≤ d i) (hs : ∑ i ∈ range n, d i ≤ n*h)
    (hchange : ∀ i < n, prefixMass P i (i+1)-prefixMass P (i+1) (i+1) ≤
      change (min (d i) (ceiling r))+e i) :
    ∑ i ∈ range (n+1), P i i ≤ 1+n*change (min h (ceiling r))+∑ i ∈ range n, e i := by
  let s i := min (d i) (ceiling r)
  have hs' : ∑ i ∈ range n, s i ≤ n*min h (ceiling r) := by
    rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ n)]
    refine le_min ((sum_le_sum fun i _ => min_le_left (d i) (ceiling r)).trans hs) ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range n) (fun i _ => min_le_right (d i) (ceiling r))
  have hp : 0 ≤ ceiling r := Real.sqrt_nonneg _
  rw [diagonal_sum,add_assoc]
  apply add_le_add hrow
  refine (sum_le_sum (s:=range n) fun i hi => hchange i (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (change_budget (le_min hh hp) (fun i hi => le_min (hd i hi) hp) hs') le_rfl

end ModularTime.Gowdy.VacuumReadout
