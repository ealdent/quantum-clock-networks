import SliceConeRoots

/-! # Characteristic speeds of a directional tilt with signed normal coefficient -/
noncomputable section
namespace ADM.Slice.Cone

variable {r u m u' m' : ℝ}

/-- The two roots are ordered regardless of the orientation of the normal. -/
def upper (r u m : ℝ) := u / r + Real.sqrt (m / r^2)
def lower (r u m : ℝ) := u / r - Real.sqrt (m / r^2)

theorem speeds (hr : r ≠ 0) (hm : 0 < m) : lower r u m < upper r u m := by
  have hs := Real.sqrt_pos.mpr (div_pos hm (sq_pos_of_ne_zero hr))
  unfold lower upper
  linarith

theorem recover_speeds (hr : r ≠ 0) (hm : 0 < m) (hm' : 0 < m')
    (ha : upper r u m = upper r u' m') (hb : lower r u m = lower r u' m') :
    u = u' ∧ m = m' := by
  unfold upper at ha
  unfold lower at hb
  have hr' := sq_pos_of_ne_zero hr
  have he : Real.sqrt (m/r^2) = Real.sqrt (m'/r^2) := by linarith only [ha,hb]
  refine ⟨(div_left_inj' hr).mp (by linarith only [ha,hb]),(div_left_inj' hr'.ne').mp ?_⟩
  rw [← Real.sq_sqrt (div_pos hm hr').le,he,Real.sq_sqrt (div_pos hm' hr').le]

#print axioms speeds
#print axioms recover_speeds
end ADM.Slice.Cone
