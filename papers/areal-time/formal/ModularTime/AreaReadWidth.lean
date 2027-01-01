import ModularTime.AreaReadProfile

/-! The angular profile is normalized, has width in the desired
range, and attains the supporting bound at its own width. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1200000

variable {a : ℝ}

theorem profile_lower (ha : 0 < a) :
    edge a ^ 2 * (π^2/3) ≤ mean a - a^2 * mass a := by
  rw [← profile_moment ha,← circle_variance,← integral_const_mul]
  refine integral_mono_ae ((circle_int (continuous_id'.pow 2)).const_mul _)
    (circle_int ((continuous_id'.pow 2).mul ((profile_cont ha).pow 2))) ?_
  filter_upwards [circle_support] with t ht
  have hn := edge_pos a
  have hx : t^2 ≤ π^2 :=
    sq_le_sq.mpr ((abs_le.mpr ⟨ht.1.le,ht.2⟩).trans (le_abs_self _))
  have he : edge a ≤ profile a t := by
    unfold profile edge quad
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hx _)
  change edge a^2*t^2 ≤ t^2*profile a t^2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le he _) (sq_nonneg _)

theorem mass_upper (ha : 0 < a) : mass a ≤ 1/a^4 := by
  rw [← profile_mass ha]
  have hi := circle_int ((profile_cont ha).pow 2)
  have h (t : ℝ) : profile a t ^ 2 ≤ 1/a^4 := by
    have he : profile a t ≤ 1/a^2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ha) (le_add_of_nonneg_right (sq_nonneg _))
    have hp : 0 ≤ profile a t := (one_div_pos.mpr (quad_pos ha _)).le
    convert pow_le_pow_left₀ hp he 2 using 1
    ring
  simpa using integral_mono hi (integrable_const _) h

theorem ratio_pos (ha : 0 < a) : 0 < mean a / mass a - a^2 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ (mass_pos ha)).mpr
  exact sub_pos.mp ((show 0 < edge a ^ 2 * (π^2/3) by
    have ho := edge_pos a; positivity).trans_le (profile_lower ha))

theorem width_pos (ha : 0 < a) : 0 < width a := sqrt_pos.mpr (ratio_pos ha)

theorem width_square (ha : 0 < a) :
    width a ^ 2 = mean a / mass a - a^2 :=
  sq_sqrt (ratio_pos ha).le

theorem width_mass (ha : 0 < a) :
    (a^2 + width a ^ 2) * mass a = mean a := by
  rw [width_square ha,add_sub_cancel,div_mul_cancel₀ _ (mass_pos ha).ne']

theorem mass_eq (ha : 0 < a) : 2*a^2*mass a = mean a + edge a := by
  unfold mass
  field_simp

theorem width_balance (ha : 0 < a) :
    (a^2+width a^2)*(mean a-edge a) = 2 * width a^2 * mean a := by
  linear_combination (a^2 + width a^2) * mass_eq ha - 2*a^2 * width_mass ha

theorem width_lt (ha : 0 < a) : width a < a := by
  have h := mass_eq ha
  have hm := mass_pos ha
  have ho := edge_pos a
  have hh : width a^2 < a^2 := by
    apply lt_of_mul_lt_mul_right _ hm.le
    linarith only [width_mass ha,h,ho]
  nlinarith only [hh,ha,width_pos ha]

theorem peak_eq (ha : 0 < a) : peak a = (a^2 + width a^2) * mean a := by
  rw [peak,div_eq_iff (mass_pos ha).ne',mul_right_comm,width_mass ha,sq]

end ModularTime.Gowdy.HistoryReader.Read
