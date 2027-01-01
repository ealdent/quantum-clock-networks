import ModularTime.AreaOrbitRemainder

/-! A deterministic integrated estimate for one draw of all the
observed matrices. No independence between frequencies is used. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset MeasureTheory
set_option maxHeartbeats 1300000
variable {R L : ℝ} {s : Finset ℕ} {e A θ : ℕ → ℝ} {η χ : ℕ → ℝ → ℝ}

def observed (A e y χ : ℝ) :=
  arctan (A*sin y+χ*(1+e+A*cos y))-arctan χ

theorem averaged_readout (hr : 0 < R) (hL : 1 ≤ L) (hs : ∀ j ∈ s, 0 < j)
    (hn : ∀ j ∈ s, 0 ≤ e j) (he : ∑ j ∈ s, e j ≤ R^2)
    (ha : ∀ j ∈ s, A j^2 ≤ (1+e j)^2-1)
    (hy : ∀ t ∈ Set.Icc (0:ℝ) π, ∀ j ∈ s, |η j t-(2*j*t+θ j)| ≤ L/j)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) π, ∀ j ∈ s, |χ j t| ≤ L/j)
    (hη : ∀ j, Continuous (η j)) (hχ : ∀ j, Continuous (χ j)) :
    (∫ t in (0:ℝ)..π, (∑ j ∈ s, observed (A j) (e j) (η j t) (χ j t))^2) ≤
    (π^3/3 + 2*π*(24*L)^2)*R^2 := by
  let f := fun t : ℝ => ∑ j ∈ s, observed (A j) (e j) (η j t) (χ j t)
  let g := fun t : ℝ => ∑ j ∈ s, arctan (A j*sin (2*j*t+θ j))
  have harc : Continuous arctan := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_arctan x).continuousAt
  have hf : Continuous (fun t => (f t)^2) := by
    unfold f observed
    fun_prop
  have hg : Continuous (fun t => ‖g t‖^2) := by
    unfold g
    fun_prop
  have h1 (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) π) :
      (f t)^2 ≤ 2*‖g t‖^2+2*(24*L*R)^2 := by
    have h : |f t - g t| ≤ 24*L*R := by
      unfold f g
      rw [← sum_sub_distrib]
      exact residual_sum hr hL hs hn he ha (hy t ht) (hc t ht)
    have hb := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hb
    rw [Real.norm_eq_abs,sq_abs]
    linarith only [hb,sq_nonneg (f t - 2*g t)]
  have hh := ((continuous_const.mul hg).add continuous_const :
    Continuous (fun t => 2*‖g t‖^2+2*(24*L*R)^2))
  refine (intervalIntegral.integral_mono_on pi_pos.le (hf.intervalIntegrable _ _)
    (hh.intervalIntegrable _ _) h1).trans ?_
  rw [intervalIntegral.integral_add ((continuous_const.mul hg :
    Continuous (fun t => 2*‖g t‖^2)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have h2 : ∑ j ∈ s, allowance (A j) ≤ 2*R^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h := sqrt_le_iff.mpr (show 0 ≤ 1+e j ∧ 1+A j^2 ≤ (1+e j)^2 from
        ⟨by linarith only [hn _ hj],by linarith only [ha _ hj]⟩)
    unfold allowance
    linarith only [h]
  have h3 : (∫ t in (0:ℝ)..π, ‖g t‖^2) ≤ π^2/6 * (π/2 * (2*R^2)) :=
    (arctan_sum hs A θ).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (by positivity)) (by positivity))
  linarith only [h3]

end ModularTime.Gowdy.Typical
