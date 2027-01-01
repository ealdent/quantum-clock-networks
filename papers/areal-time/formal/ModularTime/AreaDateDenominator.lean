import ModularTime.AreaDateWell

/-! The denominator of the derivative of the concentration profile is
increasing. This fact gives a bound linear in speed rather than squared speed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

def interiorBand := Set.Ioo (0:ℝ) (π/2)
def denominator (b : ℝ) := b^2+b*cos b/sin b
def halfSlope (b : ℝ) := cos b^2 / √(denominator b)
def scaleSq (b : ℝ) := b^2/cos b^2
def height (b : ℝ) := sin b^2-halfSlope b^2*scaleSq b

variable {b : ℝ}

theorem left_pos (hb : b ∈ interiorBand) : 0 < b := hb.1
theorem cosine_pos (hb : b ∈ interiorBand) : 0 < cos b :=
  cos_pos_of_mem_Ioo ⟨by linarith [hb.1,pi_pos],hb.2⟩
theorem sine_pos (hb : b ∈ interiorBand) : 0 < sin b :=
  sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,pi_pos])

theorem slope_positive (hb : b ∈ interiorBand) : 0 < denominator b := by
  have := left_pos hb
  have := cosine_pos hb
  have := sine_pos hb
  unfold denominator
  positivity

theorem half_positive (hb : b ∈ interiorBand) : 0 < halfSlope b := by
  have := cosine_pos hb
  have := slope_positive hb
  unfold halfSlope
  positivity

theorem mul_cos_bound (hb : b ∈ interiorBand) : b*cos b ≤ sin b := by
  have ht : 2*b ∈ Set.Icc (0:ℝ) π := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have h := chord_factor ht
  rw [cos_two_mul] at h
  apply le_of_sq_le_sq _ (sine_pos hb).le
  linarith only [h,sin_sq_add_cos_sq b]

theorem denom_derivative (hb : b ∈ interiorBand) :
    HasDerivAt denominator ((2*b*(sin b)^2+sin b*cos b-b)/(sin b)^2) b := by
  have hs := (sine_pos hb).ne'
  convert ((hasDerivAt_id' b).pow 2).add (((hasDerivAt_id' b).mul
    (hasDerivAt_cos b)).div (hasDerivAt_sin b) hs) using 1
  simp only [Pi.mul_apply]
  field_simp
  linear_combination b * sin_sq_add_cos_sq b

theorem denominator_mono : MonotoneOn denominator interiorBand := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (fun b hb => (denom_derivative hb).continuousAt.continuousWithinAt)
    (fun b hb => (denom_derivative (interior_subset hb)).hasDerivWithinAt)
  intro b hb
  have h : b ∈ interiorBand := interior_subset hb
  refine div_nonneg ?_ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (mul_cos_bound h) (cosine_pos h).le,
    congrArg (b * ·) (sin_sq_add_cos_sq b),mul_nonneg (left_pos h).le (sq_nonneg (sin b))]

theorem half_anti : AntitoneOn halfSlope interiorBand := by
  intro x hx y hy hxy
  have hi (b : ℝ) (hb : b ∈ interiorBand) : b ∈ Set.Icc (0:ℝ) π :=
    ⟨hb.1.le,by linarith [hb.2,pi_pos]⟩
  exact div_le_div₀ (sq_nonneg _)
    (pow_le_pow_left₀ (cosine_pos hy).le (antitoneOn_cos (hi x hx) (hi y hy) hxy) 2)
    (sqrt_pos.mpr (slope_positive hx)) (sqrt_le_sqrt (denominator_mono hx hy hxy))

end ModularTime.Gowdy.HistoryReader.Date
