import Exact

/- The time in Schrödinger's equation for the background energy k² s^(2q), and
   the expansion in it. -/
namespace Clock
open Filter Topology Exact

/-- The time in Schrödinger's equation, as a function of the size. -/
noncomputable def time (k q s : ℝ) : ℝ := if q = 1 then Real.log s / (2 * k) else s ^ (1 - q) / (2 * k * (1 - q))

theorem time_deriv {k q : ℝ} (k0 : 0 < k) {s : ℝ} (h : 0 < s) : HasDerivAt (time k q) (s ^ (-q) / (2 * k)) s := by
  unfold time
  by_cases e : q = 1
  · simp only [e, if_true]
    refine ((Real.hasDerivAt_log h.ne').div_const (2 * k)).congr_deriv ?_
    rw [Real.rpow_neg_one]
  · simp only [e, if_false]
    refine ((power (1 - q) h).div_const (2 * k * (1 - q))).congr_deriv ?_
    have : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
    rw [show 1 - q - 1 = -q by ring]; field_simp

/-- **Time goes on for ever exactly if q ≤ 1.** Vacuum energy, with q = 1, is the
    last case in which it does. -/
theorem for_ever {k q : ℝ} (k0 : 0 < k) : Tendsto (time k q) atTop atTop ↔ q ≤ 1 := by
  constructor
  · intro h
    by_contra n
    push_neg at n
    have z : Tendsto (time k q) atTop (𝓝 (0 / (2 * k * (1 - q)))) := by
      unfold time
      simp only [n.ne', if_false]
      have := (tendsto_rpow_neg_atTop (by linarith : 0 < q - 1)).div_const (2 * k * (1 - q))
      simpa only [neg_sub] using this
    exact not_tendsto_nhds_of_tendsto_atTop h _ z
  · intro h
    unfold time
    by_cases e : q = 1
    · simp only [e, if_true]
      exact Real.tendsto_log_atTop.atTop_div_const (by linarith)
    · simp only [e, if_false]
      have : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne h e)
      exact (tendsto_rpow_atTop this).atTop_div_const (by positivity)

/-- The speed of a length, s^(2/3), in this time. -/
noncomputable def speed (k q s : ℝ) : ℝ := 4 * k / 3 * s ^ (q - 1 / 3)

theorem speed_is {k q : ℝ} (k0 : 0 < k) {s : ℝ} (h : 0 < s) : HasDerivAt (fun s : ℝ => s ^ (2 / 3 : ℝ)) (speed k q s * (s ^ (-q) / (2 * k))) s := by
  refine (power (2 / 3) h).congr_deriv ?_
  have : s ^ (q - 1 / 3) * s ^ (-q) = s ^ (2 / 3 - 1 : ℝ) := by rw [← Real.rpow_add h]; ring_nf
  rw [speed, ← this]; field_simp; ring

/-- **The expansion speeds up exactly if q > 1/3.** -/
theorem speeds_up {k q : ℝ} (k0 : 0 < k) : StrictMonoOn (speed k q) (Set.Ioi 0) ↔ 1 / 3 < q := by
  have c : 0 < 4 * k / 3 := by linarith
  constructor
  · intro h
    by_contra n
    push_neg at n
    have := h (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr two_pos) one_lt_two
    simp only [speed, Real.one_rpow] at this
    have l := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith : q - 1 / 3 ≤ 0)
    nlinarith
  · intro h s hs t ht st
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (Set.mem_Ioi.mp hs).le st (by linarith)) c

#print axioms time_deriv
#print axioms for_ever
#print axioms speed_is
#print axioms speeds_up
end Clock
