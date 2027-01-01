import ModularTime.AreaWindowDerivative

/-! Join two intervals at a prescribed mark with the same value.
The slope sum changes sign at the first eigenvalue on the full
interval, and its reciprocal vanishes at the first internal node. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1550000
variable {x b T : ℝ}

def node (x : ℝ) := first (1-x)
def left (x : ℝ) := x ∈ Ioo (0:ℝ) (1/2)
def price (x b : ℝ) := edge b x+edge b (1-x)
def lengthSq (x b : ℝ) := mass x (unit b x) + mass (1-x) (unit b (1-x))

theorem node_bounds (hx : left x) :
    π^2 < node x ∧ node x < (2*π)^2 ∧ node x < first x := by
  have h0 := hx.1
  have h1 := hx.2
  have h2 : 0 < 1-x := by linarith
  unfold node first
  refine ⟨pow_lt_pow_left₀ ?_ pi_pos.le (by decide),
          pow_lt_pow_left₀ ?_ (by positivity) (by decide),
          pow_lt_pow_left₀ ?_ (by positivity) (by decide)⟩
  · rw [lt_div_iff₀ h2]
    linarith only [mul_pos pi_pos h0]
  · rw [div_lt_iff₀ h2]
    linarith only [mul_lt_mul_of_pos_left h1 pi_pos]
  exact div_lt_div_of_pos_left pi_pos h0 (by linarith)

theorem price_deriv (hx : left x) (hb : b < node x) :
    HasDerivAt (price x) (-lengthSq x b) b := by
  have hh : 0 < 1-x := by linarith only [hx.2]
  rw [lengthSq,neg_add]
  exact (edge_deriv hx.1 (hb.trans (node_bounds hx).2.2)).fun_add (edge_deriv hh hb)

theorem wave_step (b x y : ℝ) :
    wave b (x+y) = wave b x*speed b y+speed b x*wave b y := by
  unfold wave speed
  split_ifs
  · rw [mul_add,Real.sin_add]
    ring
  · rw [mul_add,Real.sinh_add]
    ring
  ring

theorem parts_pos (hx : left x) (hb : b < node x) :
    0 < wave b x ∧ 0 < wave b (1-x) :=
  ⟨wave_pos hx.1 (hb.trans (node_bounds hx).2.2),
    wave_pos (by linarith only [hx.2]) hb⟩

theorem price_eq (hx : left x) (hb : b < node x) :
    price x b = wave b 1/(wave b x * wave b (1-x)) := by
  obtain ⟨h1,h2⟩ := parts_pos hx hb
  have hs := wave_step b x (1-x)
  rw [add_sub_cancel] at hs
  unfold price edge
  rw [hs]
  field_simp
  ring

theorem price_pos (hx : left x) (h : b < π^2) : 0 < price x b := by
  have hb := h.trans (node_bounds hx).1
  obtain ⟨h1,h2⟩ := parts_pos hx hb
  rw [price_eq hx hb]
  exact div_pos (wave_pos one_pos (by simpa only [first,div_one] using h)) (mul_pos h1 h2)

theorem price_zero (hx : left x) : price x (π^2) = 0 := by
  rw [price_eq hx (node_bounds hx).1,wave,if_pos (sq_pos_of_pos pi_pos),
    Real.sqrt_sq pi_pos.le,mul_one,sin_pi,zero_div,zero_div]

theorem wave_negative (hb : b ∈ Ioo (π^2) ((2*π)^2)) : wave b 1 < 0 := by
  have hp := (sq_pos_of_pos pi_pos).trans hb.1
  have h1 : π < √b := (Real.lt_sqrt pi_pos.le).mpr hb.1
  have h2 := (Real.sqrt_lt' (by positivity : 0 < 2*π)).mpr hb.2
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (show √b-π < π by linarith)
  rw [Real.sin_sub_pi] at hs
  rw [wave,if_pos hp,mul_one]
  exact div_neg_of_neg_of_pos (neg_pos.mp hs) (Real.sqrt_pos.mpr hp)

theorem price_neg (hx : left x) (hb : b ∈ Ioo (π^2) (node x)) : price x b < 0 := by
  obtain ⟨h1,h2⟩ := parts_pos hx hb.2
  rw [price_eq hx hb.2]
  exact div_neg_of_neg_of_pos (wave_negative ⟨hb.1,hb.2.trans (node_bounds hx).2.1⟩) (mul_pos h1 h2)

def discount (x b : ℝ) := -(wave b x*wave b (1-x))/wave b 1

theorem discount_eq (hx : left x) (hb : b < node x) :
    discount x b = -(price x b)⁻¹ := by
  rw [discount,price_eq hx hb,inv_div,neg_div]

theorem discount_node (hx : left x) : discount x (node x) = 0 := by
  have hh : 0 < 1-x := by linarith only [hx.2]
  rw [discount,show wave (node x) (1-x) = 0 from (first_attained hh).1,
    mul_zero,neg_zero,zero_div]

theorem discount_cont (hx : left x) (hb : b ∈ Ioc (π^2) (node x)) :
    ContinuousAt (discount x) b := by
  have hw (t : ℝ) : ContinuousAt (fun z => wave z t) b := by
    have hp := (sq_pos_of_pos pi_pos).trans hb.1
    have hh : ContinuousAt (fun z : ℝ => sin (√z*t)/√z) b := by
      fun_prop (disch := exact (Real.sqrt_pos.mpr hp).ne')
    exact hh.congr (by filter_upwards [eventually_gt_nhds hp] with z hz; simp [wave,hz])
  exact ((hw x).mul (hw (1-x))).neg.div (hw 1)
    (wave_negative ⟨hb.1,hb.2.trans_lt (node_bounds hx).2.1⟩).ne

end ModularTime.Gowdy.Window
