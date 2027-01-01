import TorusGravitonEdgeGlobal

/-! # A resonant ambiguity for the first two harmonics -/

namespace ADM.Quantum.Osgood.Pair.Edge
open Real (exp sin cos log)
set_option maxHeartbeats 1200000

variable {k x t : ℝ}

private theorem ray_neg (q p : ℝ) : ray (-q) (-p) = ray q p := by
  unfold ray
  rw [Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, ← neg_add, neg_sub_neg, ← neg_sub,
    neg_div_neg_eq]

/-- At a zero of the sine, the only remaining trigonometric factor
is a common sign, which drops out of the projective reading. -/
private theorem phase_resonant (hs : sin (angle k x t) = 0) (q p : ℝ) :
    phase k x t q p =
      ray (exp (x - t) * q + (exp (-t) - exp (-x)) / k * p) (exp (t - x) * p) := by
  rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
  · simp [phase, aa, bb, cc, dd, hs, hc]
  · rw [← ray_neg, phase]
    congr 1 <;> simp [aa, bb, cc, dd, hs, hc]
    ring

private theorem shift_exp (z : ℝ) : exp (-(z - log 2)) = 2 * exp (-z) := by
  rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg,
    div_eq_mul_inv]

private theorem shift_angle (k x t : ℝ) :
    angle (2 * k) (x - log 2) (t - log 2) = 4 * angle k x t := by
  unfold angle
  rw [shift_exp, shift_exp]
  ring

private theorem shift_resonant (hs : sin (angle k x t) = 0) :
    SamePhase k x t (2 * k) (x - log 2) (t - log 2) := by
  have hs' : sin (angle (2 * k) (x - log 2) (t - log 2)) = 0 := by
    rw [shift_angle, show 4 * angle k x t = 2 * (2 * angle k x t) by ring,
      Real.sin_two_mul, Real.sin_two_mul, hs]
    ring
  have he : (exp (-(t - log 2)) - exp (-(x - log 2))) / (2 * k) =
      (exp (-t) - exp (-x)) / k := by
    rw [shift_exp, shift_exp, ← mul_sub, mul_div_mul_left _ _ two_ne_zero]
  have hphase (q p : ℝ) :
      phase k x t q p = phase (2 * k) (x - log 2) (t - log 2) q p := by
    rw [phase_resonant hs, phase_resonant hs', he, sub_sub_sub_cancel_right,
      sub_sub_sub_cancel_right]
  exact ⟨hphase 1 0, hphase 0 1, hphase 1 1⟩

/-- The two harmonics alone can agree at distinct nonzero frequencies
with both durations nonzero. The two fundamental angles are π and 4π. -/
theorem two_harmonics_counterexample :
    ∃ k x t l y u : ℝ, k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ x ≠ t ∧ y ≠ u ∧
      angle k x t = Real.pi ∧ angle l y u = 4 * Real.pi ∧
      SamePhase k x t l y u ∧ SamePhase (2 * k) x t (2 * l) y u := by
  let x := -log 2
  have hx : x ≠ 0 := neg_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have ha : angle Real.pi x 0 = Real.pi := by
    unfold angle x
    rw [neg_neg, neg_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]
    ring
  have hs : sin (angle Real.pi x 0) = 0 := ha.symm ▸ Real.sin_pi
  refine ⟨Real.pi, x, 0, 2 * Real.pi, x - log 2, 0 - log 2, Real.pi_ne_zero,
    mul_ne_zero two_ne_zero Real.pi_ne_zero, ?_, hx, ?_, ha, ?_, shift_resonant hs,
    shift_resonant ?_⟩
  · linarith only [Real.pi_pos]
  · exact fun h => hx (sub_left_inj.mp h)
  · rw [shift_angle, ha]
  · rw [show angle (2 * Real.pi) x 0 = 2 * angle Real.pi x 0 from mul_assoc _ _ _,
      Real.sin_two_mul, hs]
    ring

#print axioms two_harmonics_counterexample

end ADM.Quantum.Osgood.Pair.Edge
