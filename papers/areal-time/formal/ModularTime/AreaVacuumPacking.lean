import ModularTime.AreaVacuumMesh

/-! An ordered list of arbitrary decision regions. An upper bound on
the change of every event between consecutive marks bounds the total
success of an arbitrary reader. Gaussian shift distances then give the
sharp equally spaced curve by a supporting line. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real Set MeasureTheory Finset
set_option maxHeartbeats 1150000

def density (t : ℝ) := exp (-(t^2)/8) / √(2*π)
def change (d : ℝ) := ∫ t in (0:ℝ)..d, density t
def prefixMass (P : ℕ → ℕ → ℝ) (i m : ℕ) := ∑ j ∈ range m, P i j

theorem density_pos (x : ℝ) : 0 < density x := by unfold density;positivity

theorem density_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    density y ≤ density x := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ hx h 2])

theorem density_continuous : Continuous density := by
  unfold density
  fun_prop

theorem supporting {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    change y ≤ change x + (y-x)*density x := by
  have h (u v : ℝ) := density_continuous.intervalIntegrable (μ:=volume) u v
  have he := intervalIntegral.integral_add_adjacent_intervals (h 0 x) (h x y)
  unfold change
  rw [← he]
  apply add_le_add le_rfl
  rcases le_total x y with hxy|hyx
  · have ht := intervalIntegral.integral_mono_on hxy (h x y)
      (intervalIntegrable_const (c:=density x)) fun _ h => density_anti hx h.1
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using ht
  · have ht := intervalIntegral.integral_mono_on hyx
      (intervalIntegrable_const (c:=density x)) (h y x) fun t ht =>
        density_anti (hy.trans ht.1) ht.2
    rw [intervalIntegral.integral_const,smul_eq_mul] at ht
    rw [intervalIntegral.integral_symm]
    linarith only [ht]

theorem change_budget {d : ℕ → ℝ} {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ i < n, 0 ≤ d i) (hs : ∑ i ∈ range n, d i ≤ n*h) :
    ∑ i ∈ range n, change (d i) ≤ n*change h := by
  refine (sum_le_sum (s:=range n) (fun i hi => supporting hh (hd i (mem_range.mp hi)))).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
    (density_pos _).le)

theorem diagonal_sum (P : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), P i i = prefixMass P n (n+1) +
      ∑ i ∈ range n, (prefixMass P i (i+1)-prefixMass P (i+1) (i+1)) := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,
      show prefixMass P (n+1) (n+1+1) =
        prefixMass P (n+1) (n+1)+P (n+1) (n+1) from sum_range_succ _ _]
    ring

theorem packing {P : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {n : ℕ} {h e : ℝ}
    (hrow : ∑ j ∈ range (n+1), P n j ≤ 1)
    (hchange : ∀ i < n, prefixMass P i (i+1) - prefixMass P (i+1) (i+1) ≤
      change (d i)+e)
    (hh : 0 ≤ h) (hd : ∀ i < n, 0 ≤ d i) (hs : ∑ i ∈ range n, d i ≤ n*h) :
    ∑ i ∈ range (n+1), P i i ≤ 1+n*(change h+e) := by
  rw [diagonal_sum]
  apply add_le_add hrow
  refine (sum_le_sum (s:=range n) fun i hi => hchange i (mem_range.mp hi)).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_add]
  exact add_le_add (change_budget hh hd hs) le_rfl

end ModularTime.Gowdy.VacuumReadout
