import SliceSlopeFrame

/-! # A bounded smooth interpolation between separated periodic events -/
noncomputable section
namespace ADM.Slice.ConeGraph
open Filter Set
open scoped Topology ContDiff Real
set_option maxHeartbeats 900000

/-- A phase shift of π/2 switches the separating coordinate from sine to cosine. -/
def coord (k : Fin 3) (a : ℝ) (z : X) := Real.sin (z k + a)

def angle (k : Fin 3) (a : ℝ) (x y z : X) :=
  (π / (coord k a y - coord k a x)) * (coord k a z - coord k a x)

/-- The cosine interpolation is globally bounded even outside the segment between
the two values of the separating coordinate. It has zero slope at both events. -/
def bridge (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) (z : X) :=
  t + ((s-t)/2) * (1 - Real.cos (angle k a x y z))

variable {k : Fin 3} {a : ℝ} {x y : X}

theorem coord_separates (h : coord k a y ≠ coord k a x) :
    Real.cos (x k - y k) ≠ 1 := by
  intro he
  have hs := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl he)
  apply h
  unfold coord
  rw [show x k + a = (x k - y k) + (y k + a) by ring, Real.sin_add (x k - y k), hs, he]
  ring

theorem coord_gap (k : Fin 3) (a : ℝ) (x y : X) :
    |coord k a y - coord k a x| ≤ 2 := by
  have hy : |coord k a y| ≤ 1 := Real.abs_sin_le_one _
  have hx : |coord k a x| ≤ 1 := Real.abs_sin_le_one _
  exact (abs_sub _ _).trans (by linarith)

theorem angle_left (k : Fin 3) (a : ℝ) (x y : X) : angle k a x y x = 0 := by
  simp [angle]

theorem angle_right (h : coord k a y ≠ coord k a x) : angle k a x y y = π :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem bridge_smooth (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) :
    ContDiff ℝ ∞ (bridge k a x y t s) := by
  unfold bridge angle coord
  fun_prop

theorem bridge_periodic (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) (i : Fin 3) :
    Function.Periodic (bridge k a x y t s) ((2 * π) • TorusSpace.axis i) := by
  intro z
  by_cases h : i = k
  · simp [bridge, angle, coord, TorusSpace.axis, h, add_right_comm (z k) (2 * π),
      Real.sin_add_two_pi]
  · simp [bridge, angle, coord, TorusSpace.axis, h]

theorem bridge_deriv (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) (z : X) :
    fderiv ℝ (bridge k a x y t s) z =
      ((s-t)/2) • (Real.sin (angle k a x y z) •
        ((π / (coord k a y - coord k a x)) •
          (Real.cos (z k + a) • (ContinuousLinearMap.proj k : Cov)))) := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) k z).add_const a).sin
  have hθ := (hd.sub_const (coord k a x)).const_mul (π / (coord k a y - coord k a x))
  have h' := (((hθ.cos.const_sub 1).const_mul ((s-t)/2)).const_add t).fderiv
  refine h'.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
    neg_mul, neg_neg]
  rfl

theorem bridge_realizes (h : coord k a y ≠ coord k a x) (t s : ℝ) :
    SlopeRealizes (bridge k a x y t s) x y t s 0 0 := by
  refine ⟨bridge_smooth .., bridge_periodic k a x y t s, ?_, ?_, ?_, ?_⟩
  · simp [bridge, angle_left]
  · rw [bridge, angle_right h, Real.cos_pi]
    ring
  · intro v
    simp only [bridge_deriv, angle_left, Real.sin_zero, zero_smul, smul_zero,
      ContinuousLinearMap.zero_apply, zero_dotProduct]
  · intro v
    simp only [bridge_deriv, angle_right h, Real.sin_pi, zero_smul, smul_zero,
      ContinuousLinearMap.zero_apply, zero_dotProduct]

theorem bridge_height (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) (z : X) :
    |bridge k a x y t s z - t| ≤ |s - t| := by
  rw [bridge, add_sub_cancel_left, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc : |1 - Real.cos (angle k a x y z)| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith [Real.abs_cos_le_one (angle k a x y z)])
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ |s - t| / 2)).trans (by linarith)

/-- Only one power of the gap appears in the slope estimate. -/
theorem bridge_slope (k : Fin 3) (a : ℝ) (x y : X) (t s : ℝ) (z : X) :
    ‖fderiv ℝ (bridge k a x y t s) z‖ ≤ |s-t| / 2 * (π / |coord k a y - coord k a x|) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [bridge_deriv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (norm_le_pi_norm v k)

/-- One constant controls the height and the whole operator norm of the slope. -/
theorem bridge_small {δ t s : ℝ} (hδ : 0 < δ)
    (h : (π + 2) / δ * |s - t| < |coord k a y - coord k a x|) (z : X) :
    |bridge k a x y t s z - t| < δ ∧ ‖fderiv ℝ (bridge k a x y t s) z‖ < δ := by
  have hp : 0 < |coord k a y - coord k a x| := lt_of_le_of_lt (by positivity) h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at h
  refine ⟨(bridge_height ..).trans_lt ?_, (bridge_slope ..).trans_lt ?_⟩
  · have hb := mul_le_mul_of_nonneg_right (coord_gap k a x y) hδ.le
    nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg (s-t))]
  · rw [← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith [abs_nonneg (s-t), mul_nonneg Real.pi_pos.le (abs_nonneg (s-t))]

#print axioms bridge_realizes
#print axioms bridge_small

end ADM.Slice.ConeGraph
