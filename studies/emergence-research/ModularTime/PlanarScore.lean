import ModularTime.PlanarCircle

noncomputable section
namespace ModularTime.Undated
open Real

/-- All arguments are real correlations. The last two arguments compare each
    endpoint to the same auxiliary setting. -/
def edge (c u v : ℝ) : ℝ := 4 - 2*c - 2*√2*(u-v)

def planar (a b d : ℝ) : ℝ := edge (cos (a-b)) (cos (a-d)) (cos (b-d))

theorem edge_le (a b d : ℝ) : arc (a-b) ≤ planar a b d := by
  have h : cos (a-d) - cos (b-d) ≤ √(2-2*cos (a-b)) := by
    have ht := Real.cos_sub (a-d) (b-d)
    rw [show a-d-(b-d) = a-b by ring] at ht
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (by linarith [Real.cos_le_one (a-b)])]
    nlinarith only [ht, sq_nonneg (sin (a-d) - sin (b-d)),
      Real.sin_sq_add_cos_sq (a-d), Real.sin_sq_add_cos_sq (b-d)]
  unfold arc planar edge
  have hs := Real.sq_sqrt (show 0 ≤ 2-2*cos (a-b) by linarith [Real.cos_le_one (a-b)])
  linear_combination 2 * √2 * h + hs + Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- Sharp uniform separation inequality for six arbitrary phases. -/
theorem score (a b c d e f : ℝ) :
    bound ≤ planar a b d + planar a c e + planar b c f := by
  have h := circle (a-b) (a-c)
  rw [show a-c-(a-b)=b-c by ring] at h
  exact h.trans (add_le_add (add_le_add (edge_le a b d) (edge_le a c e)) (edge_le b c f))

theorem spatial : edge 0 (1/√2) (-(1/√2)) = 0 := by
  unfold edge
  field_simp
  ring

private lemma third : cos (2*π/3) = -(1/2) := by
  rw [show 2*π/3 = π-π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma achieve :
    planar 0 (2*π/3) (-(π/6)) = 3+2-2*√6 := by
  unfold planar edge
  rw [zero_sub, zero_sub, neg_neg, Real.cos_neg, third, Real.cos_pi_div_six,
    show 2*π/3 - -(π/6) = π-π/6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six,
    show (6 : ℝ) = 2*3 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem sharp :
    planar 0 (2*π/3) (-(π/6)) + planar 0 (-(2*π/3)) (π/6) +
      planar (2*π/3) (-(2*π/3)) (π/2) = bound := by
  have e : planar 0 (-(2*π/3)) (π/6) = planar 0 (2*π/3) (-(π/6)) := by
    unfold planar
    rw [zero_sub, neg_neg, zero_sub, Real.cos_neg, zero_sub, Real.cos_neg, zero_sub, neg_neg,
      ← Real.cos_neg (-(2*π/3)-π/6), show -(-(2*π/3)-π/6) = 2*π/3 - -(π/6) by ring]
  have f : planar (2*π/3) (-(2*π/3)) (π/2) = planar 0 (2*π/3) (-(π/6)) := by
    unfold planar
    rw [show 2*π/3 - -(2*π/3) = 0 - 2*π/3 + 2*π by ring, Real.cos_add_two_pi,
      show 2*π/3-π/2 = 0 - -(π/6) by ring, show -(2*π/3)-π/2 =
      2*π/3 - -(π/6) - 2*π by ring, Real.cos_sub_two_pi]
  rw [e, f, achieve]
  unfold bound
  ring

end ModularTime.Undated

