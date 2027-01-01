import VolumeLawGauge

/-! # The optimal simultaneous defect for two bounded readings
The denominator does not introduce an estimate in the value of the
minimax constant. Both inequalities become equalities at π/4.
-/
noncomputable section
namespace ADM.VolumeLaw
open Real Set TorusSpace
set_option maxHeartbeats 1150000

def w := cos (π/4)

theorem w_eq : w = √2/2 := cos_pi_div_four

theorem w_pos : 0 < w := by rw [w_eq]; positivity

theorem w_sq : w^2 = 1/2 := by
  rw [w_eq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def floorBound (u : ℝ) := u / den u w

theorem floor_formula (u : ℝ) : floorBound u = u / (1+u^2+√2*u) := by
  rw [floorBound,den,w_eq]
  congr 1
  ring

theorem floor_pos {u : ℝ} (hp : 0 < u) (hu : |u| < 1) : 0 < floorBound u :=
  div_pos hp (den_pos hu _)

def drift (u c : ℝ) := 2*u*(1-c^2) / den u c

theorem drift_cos {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    cos (angle u 0 x) - cos x = drift u (cos x) := by
  rw [angle,sub_zero,zero_add,boost_cos hu,drift]
  have h := (den_pos hu x).ne'
  field_simp
  unfold den
  ring

theorem drift_sin {u : ℝ} (hu : |u| < 1) (x : ℝ) :
    sin (angle u (π/2) x) - sin x = drift u (sin x) := by
  rw [angle,sin_add,sin_pi_div_two,cos_pi_div_two,one_mul,zero_mul,add_zero,
    boost_cos hu,cos_sub_pi_div_two]
  have h := den_pos hu (x-π/2)
  rw [cos_sub_pi_div_two] at h
  rw [drift]
  field_simp
  unfold den
  ring

theorem drift_w (u : ℝ) : drift u w = floorBound u := by
  rw [drift,w_sq,floorBound]
  congr 1
  ring

theorem lower_aux {x y : ℝ} (h : x^2+y^2 = 1) : x*y^2 + y*x^2 ≤ w := by
  have eq : 2*w*(w - (x*y^2+y*x^2)) =
      y^2*(w-x)^2 + x^2*(w-y)^2 + (x^2-y^2)^2/2 := by
    calc
      _ = w^2 - 2*w*(x*y^2+y*x^2) + 1/2 := by linear_combination w_sq
      _ = w^2*(x^2+y^2) - 2*w*(x*y^2+y*x^2) + (x^2+y^2)^2/2 := by rw [h]; ring
      _ = _ := by ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (by norm_num : (0:ℝ) < 2) w_pos)
  rw [eq]
  positivity

theorem drift_pair {u x y : ℝ} (hp : 0 < u) (hd : 0 < den u x) (he : x^2+y^2 = 1) :
    2*u*y^2*(den u w+2*u*(w-x)) ≤ (den u w)^2 * drift u x := by
  have eq : den u x * drift u x = 2*u*y^2 := by
    rw [drift,mul_div_cancel₀ _ hd.ne',show 1-x^2 = y^2 by linarith]
  have hn : 0 ≤ drift u x :=
    nonneg_of_mul_nonneg_right (eq.symm ▸ (by positivity : 0 ≤ 2*u*y^2)) hd
  rw [← eq]
  calc
    _ = (den u w)^2 * drift u x - (den u w - den u x)^2 * drift u x := by
      unfold den
      ring
    _ ≤ _ := sub_le_self _ (mul_nonneg (sq_nonneg _) hn)

theorem bound {u : ℝ} (hp : 0 < u) (hu : |u| < 1) (t : ℝ) :
    2 * floorBound u ≤ drift u (cos t) + drift u (sin t) := by
  have hs := sin_sq_add_cos_sq t
  have hc : cos t^2 + sin t^2 = 1 := by linarith
  have hd : 0 < den u w := den_pos hu _
  have hh := den_pos hu (t-π/2)
  rw [cos_sub_pi_div_two] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  rw [mul_add]
  refine le_trans ?_ (add_le_add (drift_pair hp (den_pos hu t) hc) (drift_pair hp hh hs))
  calc
    _ = 2*u*den u w := by rw [floorBound]; field_simp
    _ ≤ 2*u*den u w + 4*u^2*(w - (cos t*sin t^2 + sin t*cos t^2)) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (lower_aux hc)))
    _ = _ := by linear_combination -(2*u*den u w + 4*u^2*w) * hs

theorem bound_strict_zero {u : ℝ} (hp : 0 < u) :
    2 * floorBound u < drift u (cos 0) + drift u (sin 0) := by
  rw [cos_zero,sin_zero,drift,one_pow,sub_self,mul_zero,zero_div,zero_add,drift,zero_pow
    (by decide : 2 ≠ 0),sub_zero,mul_one,floorBound,← mul_div_assoc]
  apply div_lt_div_of_pos_left (by positivity) _ (by unfold den; nlinarith [mul_pos hp w_pos])
  unfold den
  nlinarith

#print axioms drift_cos
#print axioms drift_sin
#print axioms bound
#print axioms bound_strict_zero
end ADM.VolumeLaw
