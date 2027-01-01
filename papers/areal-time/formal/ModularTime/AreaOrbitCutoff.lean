import ModularTime.AreaOrbitBalance

/-! The two estimates for the averaged risk, and the matching
occupation and speed budgets for a hidden branch. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set
set_option maxHeartbeats 1350000
variable {S L δ Y k a D e : ℝ}

theorem low_weight (ha : a ∈ Icc (0:ℝ) 1) (hy : 1 ≤ Y)
    (hk : k ∈ Icc (0:ℝ) Y) :
    1+k ≤ 2*(Y^((1-a)/2))^2 * (1+k)^a := by
  have hp : 0 < Y := by linarith
  have h0 : 0 < 1+k := by linarith only [hk.1]
  have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have h := rpow_le_rpow h0.le (show 1+k ≤ 2*Y by linarith only [hk.2,hy]) h1
  rw [mul_rpow (by positivity) hp.le] at h
  have he : (Y^((1-a)/2))^2 = Y^(1-a) := by
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have h2 : (2:ℝ)^(1-a) ≤ 2 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 1-a ≤ 1 by linarith only [ha.1])
  have h3 := mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_right h2 (rpow_nonneg hp.le _)))
    (rpow_nonneg h0.le a)
  rw [← rpow_add h0,sub_add_cancel,rpow_one] at h3
  rwa [he]

theorem mean_upper (hs : 1 ≤ S) (hl : S ≤ L) (hy : 1 ≤ Y)
    (hk : 1 ≤ k) (h : max S (L/k) = Y)
    (h1 : 0 ≤ D)
    (ha : e ≤ D/S) (hb : e ≤ D/L*(1+2*k)+D/Y) :
    e ≤ 4*D/Y := by
  have hS : 0 < S := by linarith
  have hL := hS.trans_le hl
  have hY : 0 < Y := by linarith
  rcases le_total (L/k) S with h2|h2
  · rw [max_eq_left h2] at h
    rw [← h]
    exact ha.trans (div_le_div_of_nonneg_right (by linarith) hS.le)
  rw [max_eq_right h2] at h
  have he : k/L = 1/Y := by rw [← h];field_simp
  have h3 := mul_le_mul_of_nonneg_left hk (show 0 ≤ D/L by positivity)
  simp only [div_eq_mul_inv] at he hb h3 ⊢
  linarith only [hb,h3,congrArg (D*·) he]

theorem hidden_speed (hy : 1 ≤ Y)
    (hk : k ≤ 2*δ*Y^((1-a)/2)) (hk0 : 0 ≤ k) :
    (1/Y) * k^2 * Y^a ≤ 4 * δ^2 := by
  have hp : 0 < Y := by linarith
  have he : (Y^((1-a)/2))^2 * Y^a = Y := by
    rw [← rpow_mul_natCast hp.le,← rpow_add hp]
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hk0 hk 2) (by positivity)) (by positivity))
  rw [mul_pow (2*δ),mul_assoc (1/Y),mul_assoc _ _ (Y^a),he]
  apply le_of_eq
  field_simp
  ring

end ModularTime.Gowdy.Typical
