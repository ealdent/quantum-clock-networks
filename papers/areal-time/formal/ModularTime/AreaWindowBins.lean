import ModularTime.AreaWindowScale

/-! The clock can have any finite set of unobserved orthogonal
components, with a normalized error z ∈ [0,1] on each component. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 2000000
variable {x y L e t z r : ℝ}

def factor (x y L e t : ℝ) := (-price y (above L e t))*(1+odds x L e t)

theorem Regime.inner_price (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) :
    price y (above L e t) < 0 ∧
    factor x y L e t ≤ price y (below L e t)-price y (above L e t) := by
  obtain ⟨h1,h2⟩ := h.middle ht
  obtain ⟨h3,h4⟩ := ratio_bound h.loc h1 h2 hy
  rw [← h.formula ht,le_div_iff₀ (neg_pos.mpr h3)] at h4
  refine ⟨h3,?_⟩
  unfold factor
  linarith only [h4]

theorem Regime.bin_square (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) (R : Profile y) (hz : z ∈ Icc (0:ℝ) 1) :
    (price y (above L e t)+factor x y L e t*z^2)*R.p ≤
      R.k-above L e t*R.m+t*(z^2*R.m) := by
  have hq : z^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz.1 hz.2 2
  obtain ⟨h1,h2⟩ := h.middle ht
  have ha := R.inner_bound h.loc hy h1.2
  have hb := R.inner_bound h.loc hy (h2.trans (node_bounds h.loc).1)
  have hc := (h.inner_price ht hy).2
  have u := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hq)
  have v := mul_le_mul_of_nonneg_right hb (sq_nonneg z)
  have w := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg z) R.pos.1)
  rw [show below L e t = above L e t-t by unfold below above; ring] at v w
  linarith only [u,v,w]

/-- A common bound on all non-small outcomes suffices. The slack
appears additively in the conditional first absolute moment. -/
theorem Regime.bin_abs (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) (R : Profile y) (hr : 0 ≤ r)
    (hz : z ∈ Icc (0:ℝ) 1)
    (hcomp : r < z → ∃ c < π^2, above L e t-t*z^2 ≤ c ∧
      (z-r)*price x (below L e t) ≤ price x c) :
    (price y (above L e t)+factor x y L e t*(z-r))*R.p ≤
      R.k-above L e t*R.m+t*(z^2*R.m) := by
  have ha := (h.middle ht).1
  have hn := (h.inner_price ht hy).1
  have ho := h.positive ht
  have hp := h.room.1.trans ht.1
  rcases le_or_gt z r with hh | hh
  · have hf : 0 < factor x y L e t := by unfold factor; exact mul_pos (neg_pos.mpr hn) (by positivity)
    have hi := mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr hh)
    have hj := mul_nonpos_of_nonpos_of_nonneg hi R.pos.1
    have hk := mul_nonneg hp.le (mul_nonneg (sq_nonneg z) R.pos.2.1)
    linarith only [hj,hk,R.inner_bound h.loc hy ha.2]
  obtain ⟨c,hc,hc',hc''⟩ := hcomp hh
  have h1 := R.inner_bound h.loc hy (hc.trans (node_bounds h.loc).1)
  have h2 := (ratio_bound h.loc ha hc hy).2
  have h3 := div_le_div_of_nonneg_right hc'' (neg_pos.mpr (price_neg h.loc ha)).le
  rw [mul_div_assoc,← h.formula ht] at h3
  have h4 := (le_div_iff₀ (neg_pos.mpr hn)).mp (h3.trans h2)
  have h5 : price y (above L e t)+factor x y L e t*(z-r) ≤ price y c := by
    unfold factor
    linarith only [h4,mul_nonneg (neg_pos.mpr hn).le (sub_nonneg.mpr
      (show z-r ≤ 1 by linarith only [hz.2,hr]))]
  linarith only [h1,mul_le_mul_of_nonneg_right h5 R.pos.1,
    mul_le_mul_of_nonneg_right hc' R.pos.2.1]

theorem Regime.zoom (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hs : below L e t < 0) (hr : 0 ≤ r) (hd : above L e t ≤ t*r^2)
    (hz : z ∈ Icc (0:ℝ) 1) (hh : r < z) :
    ∃ c < π^2, above L e t-t*z^2 ≤ c ∧ (z-r)*price x (below L e t) ≤ price x c := by
  have ha := (sq_pos_of_pos pi_pos).trans (h.middle ht).1.1
  have h1 := (mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hh)) hs).trans (sq_pos_of_pos pi_pos)
  refine ⟨_,h1,?_,price_zoom h.loc hs ⟨sub_pos.mpr hh,by linarith only [hz.2,hr]⟩⟩
  rw [show below L e t = above L e t-t by unfold below above; ring]
  exact below_zoom ha (h.room.1.trans ht.1) hr hd hh

end ModularTime.Gowdy.Window
