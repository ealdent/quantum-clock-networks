import GowdyCovariance
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform remainder estimate away from zero area -/
noncomputable section
namespace ADM.Gowdy.Signal
open Real UV Set
set_option maxHeartbeats 1200000

variable {k s t u m : ℝ}

theorem fluctuation (hk : 0 < k) (hm : 0 < m) (hs : m ≤ s) (hu : m ≤ u) :
    |P k s u - 1| ≤ excess k m := by
  let e := excess k (min s u)
  have he : 0 ≤ e := excess_nonneg _ _
  have hle : e ≤ excess k m := by
    unfold e excess
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le (le_min hs hu) 2) (by positivity))
  obtain ⟨hl,hr⟩ := position_bounds hk (hm.trans_le hs) (hm.trans_le hu)
  change 1 ≤ P k s u * (1+e) at hl
  change P k s u ≤ 1+e at hr
  apply le_trans _ hle
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg e],by linarith⟩

theorem rate_bound (hk : 0 < k) (hm : 0 < m) (hs : m ≤ s) (hu : m ≤ u) :
    |errorRate k s u| ≤ 1/(2*k*m^4) := by
  have hp := hm.trans_le hu
  have h₁ : 4*k^3*‖(scaled k s u).beta‖^2 ≤ 1/(16*k*m^4) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (beta_uniform hk hm hs hu) 2
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*k^3)).trans_eq ?_
    unfold excess; field_simp; ring
  have h₂ : |k*(P k s u-1)/(4*u^2)| ≤ 1/(16*k*m^4) := by
    rw [abs_div,abs_mul,abs_of_pos hk,abs_of_pos (by positivity : 0 < 4*u^2)]
    have h := div_le_div₀ (mul_nonneg hk.le (excess_nonneg k m))
      (mul_le_mul_of_nonneg_left (fluctuation hk hm hs hu) hk.le) (by positivity : 0 < 4*m^2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu 2) (by norm_num))
    refine h.trans_eq ?_
    unfold excess; field_simp; ring
  have h₃ : 3/(8*k*u^4) ≤ 3/(8*k*m^4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu 4) (by positivity))
  rw [errorRate]
  have h₄ : 1/(16*k*m^4) + 1/(16*k*m^4) + 3/(8*k*m^4) = 1/(2*k*m^4) := by
    field_simp; ring
  rw [← h₄]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    (by rwa [abs_of_nonneg (by positivity : 0 ≤ 4*k^3*‖(scaled k s u).beta‖^2)]) h₂))
    (by rwa [abs_of_nonneg (by positivity : 0 ≤ 3/(8*k*u^4))]))

theorem move_bound (hk : 0 < k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    |rotated k s t t - rotated k s t s| ≤ 1/(2*k*m^4) * |t-s| := by
  have hd (u : ℝ) (hu : u ∈ Ici m) := rotated_deriv hk (hm.trans_le hs) t (hm.trans_le hu)
  have hb (u : ℝ) (hu : u ∈ Ici m) :
      ‖deriv (rotated k s t) u‖ ≤ 1/(2*k*m^4) := by
    rw [(hd u hu).deriv,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (rate_bound hk hm hs hu)
  simpa only [Real.norm_eq_abs] using (convex_Ici m).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) hb (x := s) hs (y := t) ht

#print axioms fluctuation
#print axioms rate_bound
#print axioms move_bound
end ADM.Gowdy.Signal
