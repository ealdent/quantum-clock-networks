import ModularTime.AreaWindowExact

/-! Spatial comparison of two different real spectral parameters.
On an interval shorter than the first zero, the slope difference
is monotone. The lower parameter can be negative. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1600000
variable {T r a b : ℝ}

theorem below_first (hr : 0 < r) (hl : r ≤ T) (ha : a < first T) : a < first r :=
  ha.trans_le (pow_le_pow_left₀ (div_pos pi_pos (hr.trans_le hl)).le
    (div_le_div_of_nonneg_left pi_pos.le hr hl) 2)

theorem speed_compare (ha : 0 < a) (hb : b ≤ a) (ht : a < first T)
    (hr : r ∈ Icc 0 T) (hp : 0 < T) : speed a r ≤ speed b r := by
  rw [speed,if_pos ha,speed]
  split_ifs with h1 h2
  · have h := (Real.sqrt_lt' (div_pos pi_pos hp)).mpr ht
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (sqrt_nonneg _) hr.1)
      ((mul_le_mul_of_nonneg_left hr.2 (sqrt_nonneg _)).trans (lt_div_iff₀ hp |>.mp h).le)
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hb) hr.1)
  · exact (cos_le_one _).trans (one_le_cosh _)
  exact cos_le_one _

theorem increasing {s : Set ℝ} {f g : ℝ → ℝ} (hc : Convex ℝ s)
    (hd : ∀ z ∈ s, HasDerivAt f (g z) z) (hp : ∀ z ∈ s, 0 ≤ g z) : MonotoneOn f s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hc
    (continuousOn_of_forall_continuousAt (fun z hz => (hd z hz).continuousAt))
    (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz => hp z (interior_subset hz))

theorem wave_compare (ha : 0 < a) (hb : b ≤ a) (ht : a < first T) (hp : 0 < T) :
    wave a T ≤ wave b T := by
  have h := increasing (convex_Icc 0 T)
    (f:=fun t => wave b t-wave a t) (g:=fun t => speed b t-speed a t)
    (fun z _ => ((solves b).df z).fun_sub ((solves a).df z))
    (fun z hz => sub_nonneg.mpr (speed_compare ha hb ht hz hp))
  have j := h (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp.le
  dsimp only at j
  rw [(solves a).base,(solves b).base,sub_zero] at j
  exact sub_nonneg.mp j

theorem invariant (b r : ℝ) : speed b r^2+b*wave b r^2 = 1 := by
  unfold wave speed
  rcases lt_trichotomy 0 b with h | rfl | h
  · simp only [if_pos h,div_pow,Real.sq_sqrt h.le,mul_div_cancel₀ _ h.ne']
    rw [add_comm,sin_sq_add_cos_sq]
  · simp
  simp only [if_neg (not_lt.mpr h.le),if_pos h,div_pow,Real.sq_sqrt (neg_pos.mpr h).le,
    div_neg,mul_neg,mul_div_cancel₀ _ h.ne,← sub_eq_add_neg]
  exact cosh_sq_sub_sinh_sq _

theorem slope_deriv (hr : 0 < r) (ha : a < first r) :
    HasDerivAt (edge a) (-1/wave a r^2) r := by
  have h := ((solves a).ds r).div ((solves a).df r) (wave_pos hr ha).ne'
  convert h using 1
  congr 1
  linarith only [invariant a r]

theorem slope_order (ha : 0 < a) (hb : b ≤ a) (ht : a < first T)
    (hr : 0 < r) (hl : r ≤ T) : edge b r-edge a r ≤ edge b T-edge a T := by
  have h := increasing (convex_Icc r T)
    (f:=fun t => edge b t-edge a t) (g:=fun t => -1/wave b t^2- -1/wave a t^2)
    (fun t h => (slope_deriv (hr.trans_le h.1)
      (hb.trans_lt (below_first (hr.trans_le h.1) h.2 ht))).fun_sub
      (slope_deriv (hr.trans_le h.1) (below_first (hr.trans_le h.1) h.2 ht))) (by
      intro t h
      have hi := hr.trans_le h.1
      have hj := below_first hi h.2 ht
      have hk := wave_pos hi hj
      rw [sub_nonneg,neg_div,neg_div,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hk) (pow_le_pow_left₀ hk.le
        (wave_compare ha hb hj hi) 2))
  exact h (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl

end ModularTime.Gowdy.Window
