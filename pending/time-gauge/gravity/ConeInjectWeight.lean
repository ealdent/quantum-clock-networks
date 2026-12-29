import ConeEnergyMoving

/-! # Compact averaging kernel, normalized on the unit interval -/
noncomputable section
namespace ADM.Cone.KG.Observe.Smooth
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff InnerProductSpace
set_option maxHeartbeats 900000
variable {κ v h : ℝ} {U : ℝ × ℝ → ℝ} {f g : Field}

def W (r : ℝ) := 30*r^2*(1-r)^2

def W₁ (r : ℝ) := 60*r*(1-r)*(1-2*r)

def W₂ (r : ℝ) := 60*(1-6*r*(1-r))

theorem W_cont : Continuous W := by unfold W; fun_prop

theorem W₁_cont : Continuous W₁ := by unfold W₁; fun_prop

theorem W₂_cont : Continuous W₂ := by unfold W₂; fun_prop

theorem W_deriv (r : ℝ) : HasDerivAt W (W₁ r) r := by
  have d := hasDerivAt_id' r
  convert (((d.pow 2).const_mul 30).mul ((d.const_sub 1).pow 2)) using 1
  simp only [W₁, Pi.pow_apply]
  ring

theorem W₁_deriv (r : ℝ) : HasDerivAt W₁ (W₂ r) r := by
  have d := hasDerivAt_id' r
  convert (((d.const_mul 60).mul (d.const_sub 1)).mul ((d.const_mul 2).const_sub 1)) using 1
  simp only [W₂, Pi.mul_apply]
  ring

theorem W_integral : (∫ r in (0:ℝ)..1, W r) = 1 := by
  let P := fun r : ℝ => 10*r^3-15*r^4+6*r^5
  have hp (r : ℝ) : HasDerivAt P (W r) r := by
    have d := hasDerivAt_id' r
    convert ((((d.pow 3).const_mul 10).sub ((d.pow 4).const_mul 15)).add
      ((d.pow 5).const_mul 6)) using 1
    unfold W
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    (W_cont.intervalIntegrable _ _)]
  norm_num [P]

theorem W_bound (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : |W r| ≤ 500 := by
  have h : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  rw [W, abs_of_nonneg (by positivity)]
  have e := mul_le_mul (pow_le_one₀ hr.1 hr.2 (n := 2))
    (pow_le_one₀ h (sub_le_self _ hr.1) (n := 2)) (sq_nonneg _) zero_le_one
  linarith

theorem W₁_bound (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : |W₁ r| ≤ 500 := by
  have h : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have e := mul_le_one₀ hr.2 h (sub_le_self _ hr.1)
  have e' : |1-2*r| ≤ 1 := abs_le.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [W₁, abs_mul, abs_of_nonneg (by have := hr.1; positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left e' (show 0 ≤ 60*r*(1-r) by
    have := hr.1; positivity), e]

theorem W₂_bound (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : |W₂ r| ≤ 500 := by
  have h : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have e := mul_le_one₀ hr.2 h (sub_le_self _ hr.1)
  rw [W₂, abs_le]
  constructor <;> nlinarith only [e, mul_nonneg hr.1 h]

#print axioms W_integral
#print axioms W_deriv
#print axioms W₁_deriv
end ADM.Cone.KG.Observe.Smooth
