import ModularTime.AreaChordFunction

/-! Calculus for chord slopes. Strict decrease is the sign needed to
exclude any other point of contact on the positive arc. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.DiskChord
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {t : ℝ}

theorem gap_deriv (t : ℝ) : HasDerivAt (fun t => 1-cos t) (sin t) t := by
  simpa using (hasDerivAt_cos t).const_sub 1

theorem slope_deriv (c : Cost) (ht : t ∈ arc) :
    HasDerivAt (slope c)
    (-(c.f t - c.g t*sin t + c.h t*(1-cos t))/(1-cos t)) t := by
  have hp := gap_pos ht
  convert ((((c.first t).mul (hasDerivAt_sin t)).div (gap_deriv t) hp.ne').sub
    (c.second t)) using 1
  simp only [Pi.mul_apply]
  field_simp
  linear_combination c.f t * (sin_sq_add_cos_sq t)

theorem slope_anti (c : Cost) : StrictAntiOn (slope c) arc := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _)
    (fun _ h => (slope_deriv c h).continuousAt.continuousWithinAt)
    (fun _ h => (slope_deriv c (interior_subset h)).hasDerivWithinAt) ?_
  intro x hx
  have hi := interior_subset hx
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (c.pos x hi)) (gap_pos hi)

theorem ratio_deriv (c : Cost) (d : ℝ) (ht : t ∈ arc) :
    HasDerivAt (ratio c d) ((slope c d-slope c t)/(1-cos t)) t := by
  have hp := gap_pos ht
  convert (((c.first t).sub ((hasDerivAt_sin t).const_mul (slope c d))).div
    (gap_deriv t) hp.ne') using 1
  simp only [Pi.sub_apply]
  rw [show slope c t=c.f t*sin t/(1-cos t)-c.g t from rfl]
  field_simp
  linear_combination -(slope c d) * (sin_sq_add_cos_sq t)

end ModularTime.Gowdy.HistoryReader.DiskChord
