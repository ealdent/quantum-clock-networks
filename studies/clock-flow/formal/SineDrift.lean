import ClockFlow.RealFit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The circular residual has a one-sided slope bound. The map
whose phase is measured only needs to be monotone. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

open Real

theorem sine_lip (x y : ℝ) : |sin x-sin y| ≤ |x-y| := by
  rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  have h := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem cosine_lip (x y : ℝ) : |cos x-cos y| ≤ |x-y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  have d := mul_le_of_le_one_left (abs_nonneg (sin ((x-y)/2))) (abs_sin_le_one ((x+y)/2))
  have h := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

def angular (F : ℝ → ℝ) (A B C x : ℝ) :=
  sin (F x-x)-low A B C (cos x) (sin x)

theorem sine_fall {F : ℝ → ℝ} (m : Monotone F)
    (k : ∀ x, F x-x ∈ Set.Icc (-(π/2)) (π/2)) (d : x ≤ y) :
    sin (F x-x)-sin (F y-y) ≤ y-x := by
  rcases le_total (F x-x) (F y-y) with p|p
  · exact (sub_nonpos.mpr (monotoneOn_sin (k _) (k _) p)).trans (sub_nonneg.mpr d)
  have t := (le_abs_self _).trans (sine_lip (F x-x) (F y-y))
  rw [abs_of_nonneg (sub_nonneg.mpr p)] at t
  linarith [m d]

variable {A B C : ℝ} {F : ℝ → ℝ}

theorem Bound.angular_fall (b : Bound A B C D) (p : D ≤ 1/1000000)
    (m : Monotone F) (k : ∀ x, F x-x ∈ Set.Icc (-(π/2)) (π/2)) (d : x ≤ y) :
    angular F A B C x-angular F A B C y ≤ 2*(y-x) := by
  have u := mul_le_mul b.second (cosine_lip x y) (abs_nonneg _) (by linarith [b.positive])
  have v := mul_le_mul b.third (sine_lip x y) (abs_nonneg _) (by linarith [b.positive])
  rw [← abs_mul,abs_of_nonpos (sub_nonpos.mpr d),abs_le] at u v
  unfold angular low
  linarith only [sine_fall m k d,u.1,v.1,
    mul_le_mul_of_nonneg_right (show 4*D ≤ 1 by linarith) (sub_nonneg.mpr d)]

theorem Bound.angular_crest (b : Bound A B C D) (p : D ≤ 1/1000000)
    (c : Continuous F) (m : Monotone F)
    (k : ∀ x, F x-x ∈ Set.Icc (-(π/2)) (π/2))
    (e : ∀ x, (∫ z in x..x+1, (angular F A B C z)^2) ≤ 8*W^2) :
    Crest (angular F A B C) W where
  continuous := by unfold angular low; fun_prop
  slow _ _ := b.angular_fall p m k
  energy := e
  bounded t := by
    have v := low_bound (show |A|+|B| ≤ 4*D by linarith [b.first,b.second]) (abs_cos_le_one t)
    have u : |C*sin t| ≤ 2*D := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans b.third
    unfold angular low
    apply (abs_sub _ _).trans
    linarith [abs_sin_le_one (F t-t), abs_add_le (A+B*cos t) (C*sin t)]

end ClockFlow.Calibration
