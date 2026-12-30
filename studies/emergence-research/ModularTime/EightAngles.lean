import ModularTime.EightPlanar

noncomputable section
namespace ModularTime.Undated
open Real

theorem threeAngles (a b c d : ℝ) :
    cos (a-d)+cos (c-d)-cos (b-d) ≤ √(3+2*cos (a-c)-2*cos (a-b)-2*cos (c-b)) := by
  have diff (x y : ℝ) :
      cos (x-y) = cos (x-d)*cos (y-d) + sin (x-d)*sin (y-d) := by
    simpa using Real.cos_sub (x-d) (y-d)
  have h :
      (cos (a-d)+cos (c-d)-cos (b-d))^2 + (sin (a-d)+sin (c-d)-sin (b-d))^2 =
      3+2*cos (a-c)-2*cos (a-b)-2*cos (c-b) := by
    rw [diff a c, diff a b, diff c b]
    linear_combination Real.sin_sq_add_cos_sq (a-d) + Real.sin_sq_add_cos_sq (b-d) +
      Real.sin_sq_add_cos_sq (c-d)
  rw [← h]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem twoAngles (a b d : ℝ) : cos (a-d)+cos (b-d) ≤ √(2+2*cos (a-b)) := by
  have ht := Real.cos_sub (a-d) (b-d)
  rw [show a-d-(b-d) = a-b by ring] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by linarith [Real.neg_one_le_cos (a-b)])]
  nlinarith only [ht, sq_nonneg (sin (a-d) + sin (b-d)),
    Real.sin_sq_add_cos_sq (a-d), Real.sin_sq_add_cos_sq (b-d)]

/-- Three main settings a,b,c and three auxiliaries d,e,f. -/
def eight (F : ℝ → ℝ) (a b c d e f : ℝ) :=
  F (a-d)+F (c-d)-F (b-d) + ((F (a-e)+F (b-e)) + (F (c-f)+F (b-f))) - k*F (a-c)

theorem eightAngles (a b c d e f : ℝ) : eight cos a b c d e f ≤ 7*k := by
  have h := capPlanar (a-b) (c-b)
  rw [show a-b-(c-b) = a-c by ring] at h
  exact le_trans (sub_le_sub_right (add_le_add (threeAngles a b c d)
    (add_le_add (twoAngles a b e) (twoAngles c b f))) _) h

theorem eightSharp :
    eight cos 0 (π/3) 0 (-(π/6)) (π/6) (π/6) = 7*k := by
  unfold eight k
  rw [zero_sub, neg_neg, show π/3 - -(π/6) = π/2 by ring, Real.cos_pi_div_two,
    zero_sub, Real.cos_neg, show π/3 - π/6 = π/6 by ring, Real.cos_pi_div_six,
    sub_self, Real.cos_zero]
  ring

end ModularTime.Undated

