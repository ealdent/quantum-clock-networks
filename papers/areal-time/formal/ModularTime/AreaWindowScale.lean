import ModularTime.AreaWindowLaw

/-! Comparing prices at two spectral scales. This turns integrated
squared errors into a bound for the conditional first absolute moment
when the lower spectral parameter goes to minus infinity. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1600000
variable {b x y z r T : ℝ}

theorem edge_down (hb : b < first T) (hy : 0 < y) (hl : y ≤ T) :
    edge b T ≤ edge b y := by
  have h := increasing (convex_Icc y T)
    (f:=fun t => -edge b t) (g:=fun t => -(-1/wave b t^2))
    (fun t h => (slope_deriv (hy.trans_le h.1) (below_first (hy.trans_le h.1) h.2 hb)).neg)
    (fun t _ => neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  exact neg_le_neg_iff.mp (h (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl)

theorem edge_zoom (hb : b < 0) (hz : 0 < z) (r : ℝ) :
    edge (z^2*b) r = z*edge b (z*r) := by
  have h0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hz) hb
  have h : √(-(z^2*b)) = z*√(-b) := by
    rw [← mul_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hz.le]
  simp only [edge,wave,speed,if_neg (not_lt.mpr h0.le),if_pos h0,if_neg (not_lt.mpr hb.le),
    if_pos hb,h,mul_assoc,mul_left_comm z (√(-b))]
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  ring

theorem price_zoom (hx : left x) (hb : b < 0) (hz : z ∈ Ioc (0:ℝ) 1) :
    z*price x b ≤ price x (z^2*b) := by
  have h (r : ℝ) (hr : 0 < r) : z*edge b r ≤ edge (z^2*b) r := by
    rw [edge_zoom hb hz.1]
    exact mul_le_mul_of_nonneg_left
      (edge_down (hb.trans_le (sq_nonneg _)) (mul_pos hz.1 hr)
        (mul_le_of_le_one_left hr.le hz.2)) hz.1.le
  rw [price,price,mul_add]
  exact add_le_add (h x hx.1) (h (1-x) (by linarith only [hx.2]))

theorem below_zoom {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hr : 0 ≤ r) (hd : a ≤ t*r^2) (hz : r < z) :
    a-t*z^2 ≤ (z-r)^2*(a-t) := by
  have hh : 0 ≤ t*r*(z-r) := mul_nonneg (mul_nonneg ht.le hr) (sub_nonneg.mpr hz.le)
  linarith only [hh,hd,mul_nonneg ha.le (sq_nonneg (z-r))]

end ModularTime.Gowdy.Window
