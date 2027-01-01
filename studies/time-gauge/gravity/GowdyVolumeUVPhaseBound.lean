import GowdyVolumeUVPhaseCalc

/-! # Decay of the off-diagonal coefficient and the corrected first column

One use of the first corrected equation gains one inverse frequency.
The second equation only contains q v and q² v. The first bound on v
controls q v and the determinant bound controls q² v.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set Complex
open scoped Topology InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

namespace Phase

def firstBound (T : ℝ) :=
  let G := Real.exp (2*|T|)
  Real.exp T * ((G + G) * (2*|T|) + 1 + G)

theorem firstBound_pos (T : ℝ) : 0 < firstBound T := by
  unfold firstBound
  dsimp only
  positivity

variable {w a b T : ℝ} (p : Pair w a)

theorem fast_estimate (hw : w ≠ 0) (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖p.v b‖ ≤ firstBound T / |w| := by
  let G := Real.exp (2*|T|)
  let D := Real.exp T / |w|
  have hD : 0 ≤ D := div_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hd (t) (ht : |t| ≤ T) :
      ‖Complex.exp (d w t) * (q w t * (p.v t / 2 - p.u t))‖ ≤ D * (G + G) := by
    have hu : ‖p.u t‖ ≤ G := p.u_growth ha ht
    have hv := (p.v_le_u t).trans hu
    rw [norm_mul, exp_d_norm, one_mul, norm_mul]
    refine mul_le_mul (q_bound w ht) ((norm_sub_le _ _).trans (add_le_add ?_ hu))
      (norm_nonneg _) hD
    rw [norm_div, norm_two_c]
    exact (half_le_self (norm_nonneg _)).trans hv
  have hdist := strip_distance (fast_derivative p hw) hd ha hb
  have hi : ‖fast p a‖ ≤ D := by
    rw [fast, p.u_init, p.v_init, mul_one, zero_add, norm_mul, exp_d_norm, one_mul]
    exact q_bound _ ha
  calc
    ‖p.v b‖ ≤ ‖fast p b‖ + ‖q w b * p.u b‖ := by
      rw [fast, norm_mul, exp_d_norm, one_mul]
      simpa only [add_sub_cancel_right] using norm_sub_le (p.v b + q w b * p.u b)
        (q w b * p.u b)
    _ ≤ (‖fast p b - fast p a‖ + ‖fast p a‖) + ‖q w b * p.u b‖ := by
      exact add_le_add (norm_le_norm_sub_add (fast p b) (fast p a)) le_rfl
    _ ≤ (D * (G + G) * (2*|T|) + D) + D * G := by
      rw [norm_mul]
      exact add_le_add (add_le_add hdist hi)
        (mul_le_mul (q_bound w hb) (p.u_growth ha hb) (norm_nonneg _) hD)
    _ = firstBound T / |w| := by
      unfold firstBound G D
      ring

def secondBound (T : ℝ) :=
  let H := Real.exp T * firstBound T
  let K := (Real.exp T)^2 * Real.exp (2*|T|)
  (H + K) * (2*|T|) + H

theorem secondBound_pos (T : ℝ) : 0 < secondBound T := by
  have h := firstBound_pos T
  unfold secondBound
  dsimp only
  positivity

private theorem qv (hw : w ≠ 0) (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖q w b * p.v b‖ ≤ Real.exp T * firstBound T / w^2 := by
  rw [norm_mul, ← sq_abs w, sq, ← div_mul_div_comm]
  exact mul_le_mul (q_bound w hb) (fast_estimate p hw ha hb) (norm_nonneg _)
    (div_nonneg (Real.exp_pos _).le (abs_nonneg _))

private theorem qqv (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖q w b * p.v b * (q w b / 2)‖ ≤
      (Real.exp T)^2 * Real.exp (2*|T|) / w^2 := by
  rw [norm_mul, norm_mul, norm_div, norm_two_c, mul_right_comm]
  calc
    _ ≤ (Real.exp T / |w|)^2 * Real.exp (2*|T|) := by
      rw [show ‖q w b‖ * (‖q w b‖ / 2) = ‖q w b‖^2 / 2 by ring]
      exact mul_le_mul ((half_le_self (sq_nonneg _)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (q_bound w hb) 2))
        ((p.v_le_u _).trans (p.u_growth ha hb)) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by rw [div_pow, sq_abs, div_mul_eq_mul_div]

theorem slow_estimate (hw : w ≠ 0) (ha : |a| ≤ T) (hb : |b| ≤ T) :
    ‖turn w a b * p.u b - 1‖ ≤ secondBound T / w^2 := by
  let H := Real.exp T * firstBound T
  let K := (Real.exp T)^2 * Real.exp (2*|T|)
  have hd (t) (ht : |t| ≤ T) :
      ‖turn w a t * (q w t * p.v t * (1 - q w t / 2))‖ ≤ H / w^2 + K / w^2 := by
    rw [norm_mul, turn_norm, one_mul, mul_sub, mul_one]
    exact (norm_sub_le _ _).trans (add_le_add (qv p hw ha ht) (qqv p ha ht))
  have hdist := strip_distance (slow_derivative p hw) hd ha hb
  have hi : slow p a = 1 := by
    rw [slow, turn_initial, p.u_init, p.v_init, mul_zero, sub_zero, mul_one]
  rw [hi] at hdist
  calc
    ‖turn w a b * p.u b - 1‖ =
        ‖(slow p b - 1) + turn w a b * (q w b * p.v b)‖ := by
      rw [slow, mul_sub, sub_right_comm, sub_add_cancel]
    _ ≤ ‖slow p b - 1‖ + ‖turn w a b * (q w b * p.v b)‖ := norm_add_le _ _
    _ ≤ (H / w^2 + K / w^2) * (2*|T|) + H / w^2 := by
      rw [norm_mul, turn_norm, one_mul]
      exact add_le_add hdist (qv p hw ha hb)
    _ = _ := by
      unfold secondBound H K
      ring

#print axioms firstBound
#print axioms firstBound_pos
#print axioms fast_estimate
#print axioms secondBound
#print axioms secondBound_pos
#print axioms slow_estimate

end Phase
end ADM.Gowdy.VolumeUV
