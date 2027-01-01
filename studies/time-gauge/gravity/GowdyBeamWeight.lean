import GowdyBeamTrig

/-! # A uniform quantitative lower bound on neutral projection -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Real (sin cos exp)
open Defect (K K_pos K_gt)

theorem density_le {k : ℝ} (hk : 1 ≤ k) (r : ℝ) :
    density k r ≤ 2*r^2 := by
  have hp : 0 < k := by linarith
  have hb : 1/(8*k^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  rw [density]
  calc
    _ ≤ (1+1)*r^2 / k := by gcongr
    _ ≤ _ := by norm_num; exact div_le_self (by positivity) hk

theorem damping_le {k : ℝ} (hk : 1 ≤ k) (r x : ℝ) :
    damping k r x ≤ 2*(r*k*x)^2 := by
  have h (c : ℝ) (hc : 1 ≤ c) : density c r * gap (c*x) ≤ r^2*(c*x)^2 := by
    have he := mul_le_mul (density_le hc r) (gap_bound (c*x)) (gap_nonneg _) (by positivity)
    exact he.trans_eq (by ring)
  have h₁ := h 1 le_rfl
  rw [one_mul] at h₁
  have h₂ := h k hk
  have hs := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) (sq_nonneg x)) (sq_nonneg r)
  unfold damping
  linarith

theorem damping_ge {k : ℝ} (hk : 0 < k) (r x : ℝ) :
    r^2*gap x ≤ damping k r x := by
  apply le_add_of_le_of_nonneg
  · refine mul_le_mul_of_nonneg_right ?_ (gap_nonneg x)
    unfold density
    nlinarith
  exact mul_nonneg (by unfold density; positivity) (gap_nonneg _)

theorem integrand_lower (n : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    exp (-damping (K n) r x) - 6*(K n)^4/r^2 ≤ integrand (K n) r x := by
  have hg := gap_nonneg x
  have h := Real.pow_div_factorial_le_exp (r^2*gap x) (by positivity) 3
  norm_num [Nat.factorial] at h
  have he := h.trans (Real.exp_le_exp.mpr (damping_ge (K_pos n) r x))
  have hk := K_pos n
  have hx : gap (twist (K n) r x) ≤ 6*(K n)^4/r^2 * exp (damping (K n) r x) := by
    refine (twist_bound n r x).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    exact le_of_eq (by ring)
  have hi := (mul_le_mul_of_nonneg_left hx (Real.exp_pos (-damping (K n) r x)).le)
  rw [mul_left_comm,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at hi
  unfold gap at hi
  unfold integrand
  linarith

theorem positive_core {k r : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    exp (-2)/(r*k) ≤ ∫ x in (0:ℝ)..circumference, exp (-damping k r x) := by
  have hr' : 0 < r := by linarith
  have hk' : 0 < k := by linarith
  let d := 1/(r*k)
  have hd : 0 < d := by unfold d; positivity
  have hb : d ≤ circumference := by
    have h := one_le_mul_of_one_le_of_one_le hr hk
    unfold circumference d
    have hs := Real.abs_sin_le_abs (x:=Real.pi/2)
    rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity)] at hs
    linarith [one_div_le_one_div_of_le zero_lt_one h]
  have he : Continuous (fun x => exp (-damping k r x)) := by unfold damping gap; fun_prop
  have h1 : exp (-2)/(r*k) ≤ ∫ x in (0:ℝ)..d, exp (-damping k r x) := by
    have ha : exp (-2)/(r*k) = ∫ _ in (0:ℝ)..d, exp (-2) := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      unfold d
      ring
    rw [ha]
    apply intervalIntegral.integral_mono_on hd.le (continuous_const.intervalIntegrable _ _)
      (he.intervalIntegrable _ _)
    intro x hx
    have hpu : r*k*x ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hx.2
    have hpl : 0 ≤ r*k*x := mul_nonneg (by positivity) hx.1
    exact Real.exp_le_exp.mpr (by nlinarith [damping_le hk r x])
  rw [← intervalIntegral.integral_add_adjacent_intervals (he.intervalIntegrable 0 d)
    (he.intervalIntegrable d circumference)]
  exact le_add_of_le_of_nonneg h1 (intervalIntegral.integral_nonneg hb fun _ _ => (Real.exp_pos _).le)

theorem weight_estimate (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    circumference * (exp (-2)/(r*K n) - circumference * (6*K n^4/r^2)) ≤ weight n r ^ 2 := by
  have he : Continuous (fun x => exp (-damping (K n) r x)) := by unfold damping gap; fun_prop
  have hi : Continuous (integrand (K n) r) := by unfold integrand damping gap twist; fun_prop
  have hl := intervalIntegral.integral_mono_on (μ:=volume) circumference_pos.le
    ((he.sub (continuous_const (y:=6*K n^4/r^2))).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _) (fun x _ => integrand_lower n (zero_lt_one.trans_le hr) x)
  rw [intervalIntegral.integral_sub (he.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hl
  rw [weight_sq]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub (positive_core (K_gt n).le hr) le_rfl).trans hl) circumference_pos.le

def reserve : ℝ := circumference * exp (-2)/2

theorem reserve_pos : 0 < reserve := by
  have := circumference_pos
  unfold reserve
  positivity

theorem weight_lower (n : ℕ) {r : ℝ} (hr : 1 ≤ r)
    (hc : 12*circumference*K n^5 ≤ exp (-2)*r) :
    reserve ≤ weight n r^2 * (r*K n) := by
  have hk := K_pos n
  have hp := circumference_pos
  have hr' : 0 < r := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_estimate n hr) (by positivity))
  unfold reserve
  field_simp
  linarith
#print axioms integrand_lower
#print axioms weight_lower

end ADM.Gowdy.Beam
