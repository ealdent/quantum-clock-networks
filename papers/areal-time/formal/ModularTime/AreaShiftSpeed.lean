import ModularTime.AreaShiftUniform

/-! Envelope derivative at the minimizing angle. There is no derivative of the
minimizer in this calculation, even when the preferred branch meets the cut. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def chord (x : ℝ) := 2-2*cos x
def action (a t y : ℝ) := chord a/y+(t-a)^2/(1-y)

variable {a t y : ℝ}

theorem chord_nonneg (t : ℝ) : 0 ≤ chord t := by
  unfold chord
  linarith [cos_le_one t]

theorem price_deriv (hy : 0 < y) (hu : y < 1)
    (ha : y*(t-a)=(1-y)*sin a) :
    HasDerivAt (action a t) (-(chord a)^2/(4*y^2)) y := by
  have h1 := (hasDerivAt_const y (chord a)).div (hasDerivAt_id' y) hy.ne'
  have h2 := (hasDerivAt_const y ((t-a)^2)).div ((hasDerivAt_id' y).const_sub 1) (sub_pos.mpr hu).ne'
  have h3 := congrArg (fun x : ℝ => x^2) ha
  dsimp only at h3
  convert h1.add h2 using 1
  dsimp only
  unfold chord
  have hh := sub_pos.mpr hu
  field_simp
  linear_combination -4*h3 - 4*(1-y)^2*sin_sq_add_cos_sq a

theorem point_bound {s : ℝ} (hy : 0 < y) (hs : 0 < s)
    (hl : chord a/y ≤ s) (ht : s ≤ t^2) (hc : |t| ≤ π)
    (hb : 0 < chord t) :
    (chord a)^2/(4*y^2*s*chord t) ≤ π^2/16 := by
  have h1 : chord a^2 ≤ s^2*y^2 :=
    (pow_le_pow_left₀ (chord_nonneg a) ((div_le_iff₀ hy).mp hl) 2).trans_eq
      (mul_pow _ _ _)
  have h2 : 4*t^2 ≤ π^2*chord t := by
    have hn := cos_le_one_sub_mul_cos_sq hc
    have := pi_pos
    field_simp at hn
    unfold chord
    linarith only [hn]
  have h3 : 4*s ≤ π^2*chord t := by linarith only [h2,ht]
  field_simp
  linarith only [h1,mul_le_mul_of_nonneg_right h3 (show 0 ≤ s*y^2 by positivity)]

end ModularTime.Gowdy.HistoryReader.Shift
