import ModularTime.AreaOrbitGenerator

/-! The independent part of the covariance controls the remainder
even when the harmonic weights range over several powers. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset
set_option maxHeartbeats 1150000
variable {d Y w j v : ℝ} {a b c z : ℂ}

theorem floor_entry (hy : 0 < Y) (hw : 0 < w) (hj : 0 < j)
    (h1 : d^2 ≤ v) (h2 : Y ≤ v*w*j^2)
    (ha : ‖a-c‖ ≤ d/j) (hb : ‖a‖+‖b‖ ≤ 1/j) :
    ‖velocity a b z-c‖^2/v ≤ 2*(1/j^2+w*‖z‖^2/Y) := by
  have hp : 0 < v := by
    by_contra! h
    have he := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hw.le)
      (sq_nonneg j)
    linarith only [hy,h2,he]
  have hl := (velocity_residual a b z c).trans
    (add_le_add ha (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  have h3 : (d/j)^2 ≤ v*(1/j^2) := by
    rw [div_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have h4 : (1/j*‖z‖)^2 ≤ v*(w*‖z‖^2/Y) := by
    rw [one_div,← div_eq_inv_mul,div_pow,← mul_div_assoc,div_le_div_iff₀
      (by positivity) hy]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z‖)]
  rw [div_le_iff₀ hp]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hl 2,h3,h4,
    sq_nonneg (d/j-1/j*‖z‖)]

theorem regular_block {ι : Type*} {r : Finset ι} {f : ι → ℝ} {C : ℝ}
    (hf : ∀ i ∈ r, 0 ≤ f i)
    (hc : ∀ i ∈ r, ∀ k ∈ r, f i ≤ C*f k) :
    (r.card:ℝ)*(∑ i ∈ r, (f i)^2) ≤ C*(∑ i ∈ r, f i)^2 := by
  have h (i : ι) (hi : i ∈ r) :
      (r.card:ℝ)*f i ≤ C*(∑ k ∈ r, f k) := by
    rw [mul_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=r) (f:=fun _ => f i) (fun k hk => hc i hi k hk)
  rw [sq (∑ i ∈ r, f i),← mul_assoc C,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i hi) (hf i hi)

end ModularTime.Gowdy.Typical
