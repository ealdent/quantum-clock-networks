import GowdyVolumeUVFirstBase

/-! # Freezing the exponential in the first approximation

The displacement of the two phases is bounded by Taylor remainders
at both endpoints. The oriented change of variables works for both
signs of the time increment, including the zero increment. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem born_eq (w b : ℝ) :
    born w b = ∫ t in (0:ℝ)..b, phase (w*(Real.exp t - Real.exp b))/2 := by
  rw [born,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← mul_div_assoc,← Complex.exp_add,Weyl.phase,Phase.d,Phase.d]
  push_cast
  congr 2
  ring

theorem profile_rescale (w b : ℝ) :
    (b:ℂ) * profile (w*b) = ∫ t in (0:ℝ)..b, phase (w*(t-b))/2 := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => phase (w*(t-b))/2) b
  rw [mul_zero,mul_one,Complex.real_smul] at he
  rw [← he,profile]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [Weyl.phase]
  push_cast
  congr 2
  ring

variable {w b : ℝ}

private theorem phase_error (w : ℝ) (hb : |b| ≤ 1) {t : ℝ} (ht : |t| ≤ |b|) :
    ‖phase (w*(Real.exp t - Real.exp b))/2 - phase (w*(t-b))/2‖ ≤ |w| * |b|^2 := by
  have he : |(Real.exp t - Real.exp b) - (t-b)| ≤ 2 * |b|^2 := by
    rw [show Real.exp t - Real.exp b - (t-b) =
      (Real.exp t-1-t) - (Real.exp b-1-b) by ring,sq_abs,two_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((Real.abs_exp_sub_one_sub_id_le (ht.trans hb)).trans (sq_le_sq.mpr ht))
      (Real.abs_exp_sub_one_sub_id_le hb))
  rw [← sub_div,norm_div,norm_two_c]
  refine (div_le_div_of_nonneg_right (VolumePhase.phase_lipschitz _ _) (by norm_num)).trans ?_
  rw [← mul_sub,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg w)]

theorem born_profile_bound (w : ℝ) (hb : |b| ≤ 1) :
    ‖born w b - (b:ℂ) * profile (w*b)‖ ≤ |w*b| * |b|^2 := by
  have hf : Continuous (fun t => phase (w*(Real.exp t - Real.exp b))/2) :=
    (Weyl.phase_cont.comp (continuous_const.mul
      (Real.continuous_exp.sub continuous_const))).div_const _
  have hg : Continuous (fun t => phase (w*(t-b))/2) :=
    (Weyl.phase_cont.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).div_const _
  rw [born_eq,profile_rescale,← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have h (t : ℝ) (ht : t ∈ uIoc 0 b) : |t| ≤ |b| := by
    simpa only [sub_zero] using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => phase_error w hb (h t ht))).trans_eq ?_
  rw [abs_mul,sub_zero]
  ring

theorem Pair.profile_bound (p : Pair w 0) (hb : |b| ≤ 1) :
    ‖p.v b - (b:ℂ) * profile (w*b)‖ ≤ Real.exp 2 * (1+|w*b|) * |b|^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (born w b) _).trans
    ((add_le_add (p.born_bound hb) (born_profile_bound w hb)).trans ?_)
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ Real.exp 2 * |b|^2 by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ |w*b| * |b|^2 by positivity)]

theorem Pair.profile_scaled_bound (p : Pair w 0) (hb : |b| ≤ 1) (hb0 : b ≠ 0) :
    ‖p.v b / (b:ℂ) - profile (w*b)‖ ≤ Real.exp 2 * (1+|w*b|) * |b| := by
  have he : p.v b / (b:ℂ) - profile (w*b) = (p.v b - (b:ℂ) * profile (w*b)) / (b:ℂ) := by
    rw [sub_div,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hb0)]
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr hb0),
    mul_assoc _ |b|,← sq]
  exact p.profile_bound hb

#print axioms born_eq
#print axioms profile_rescale
#print axioms born_profile_bound
#print axioms Pair.profile_bound
#print axioms Pair.profile_scaled_bound

end ADM.Gowdy.VolumeUV
