import ModularTime.AreaShiftFold

/-! Two weighted triangle inequalities. The chord lower bound is exact at
one end and the lower bound using arc length is exact at the other. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {y a t : ℝ}

theorem chord_le_arc (t : ℝ) : chord t ≤ t^2 := by
  unfold chord
  linarith only [one_sub_sq_div_two_le_cos (x := t)]

theorem chord_lower (ht : |t| ≤ π) : 4*t^2 ≤ π^2*chord t := by
  have hn := cos_le_one_sub_mul_cos_sq ht
  have := pi_pos
  field_simp at hn
  unfold chord
  linarith only [hn]

theorem split_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u v : ℝ) :
    (u+v)^2/(x+y) ≤ u^2/x + v^2/y := by
  field_simp
  linarith only [sq_nonneg (x*v-y*u)]

theorem chord_abs (t : ℝ) : (2*|sin (t/2)|)^2 = chord t := by
  rw [mul_pow,sq_abs,sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold chord
  ring

theorem chord_triangle (t a : ℝ) :
    2*|sin (t/2)| ≤ 2*|sin (a/2)| + |t-a| := by
  have h1 := abs_add_le (sin (a/2)*cos ((t-a)/2)) (cos (a/2)*sin ((t-a)/2))
  rw [← sin_add,show a/2+(t-a)/2=t/2 by ring,abs_mul,abs_mul] at h1
  have h2 := mul_le_of_le_one_right (abs_nonneg (sin (a/2))) (abs_cos_le_one ((t-a)/2))
  have h3 := (mul_le_of_le_one_left (abs_nonneg (sin ((t-a)/2)))
    (abs_cos_le_one (a/2))).trans abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h3
  linarith only [h1,h2,h3]

theorem action_lo (hy : y ∈ Ioo (0:ℝ) 1) (t a : ℝ) : chord t ≤ action a t y := by
  have h := split_sq hy.1 (sub_pos.mpr hy.2) (2*|sin (a/2)|) |t-a|
  rw [add_sub_cancel,div_one,chord_abs,sq_abs] at h
  rw [← chord_abs t]
  exact (pow_le_pow_left₀ (by positivity) (chord_triangle t a) 2).trans h

def scale (y : ℝ) := π^2*y/4+(1-y)

theorem action_lo_arc (hy : y ∈ Ioo (0:ℝ) 1) (ha : |a| ≤ π) (t : ℝ) :
    t^2/scale y ≤ action a t y := by
  have hp := hy.1
  have h := split_sq (show 0 < π^2*y/4 by positivity) (sub_pos.mpr hy.2) a (t-a)
  rw [add_sub_cancel] at h
  apply h.trans
  apply add_le_add _ le_rfl
  field_simp
  linarith only [chord_lower ha]

end ModularTime.Gowdy.HistoryReader.Shift
