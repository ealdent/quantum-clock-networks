import SliceWeylSmearBase

/-! # A nonvanishing first harmonic on the compact box and the smoothing multiplier -/
noncomputable section
namespace ADM.Slice.Tidal.Smear
open WaveSharp MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {δ : ℝ}

open AddCircle

/-- On a short arc the real part of the first harmonic has a uniform positive lower bound. -/
private theorem arc_cos {z : CircleT} (hz : ‖z‖ ≤ 1) :
    (1:ℝ)/2 ≤ (fourier (-1) z).re := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [fourier_real,phase,Complex.exp_ofReal_mul_I_re]
  norm_num
  have h := (chord_circle x).trans hz
  have hl := abs_le.mp (show |Real.sin (x/2)| ≤ 1/2 by linarith)
  have he := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at he
  nlinarith [Real.sin_sq_add_cos_sq (x/2),mul_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hl.2)]

theorem box_first (hd : 0 < δ) (hu : δ ≤ 1) : 1/2 ≤ (coeff δ 1).re := by
  have hb : Integrable (box δ 0) μ := (mem_box δ 0).integrable (by norm_num)
  have hi : Integrable (fun z : CircleT => fourier (-1) z • box δ 0 z) μ :=
    hb.bdd_mul (fourier (-1)).continuous.aestronglyMeasurable
      ⟨1,fun z => (show ‖fourier (-1) z‖ = 1 from Circle.norm_coe _).le⟩
  have little : (∫ z, (1/2:ℝ) * (box δ 0 z).re ∂μ) = 1/2 := by
    rw [integral_const_mul,show (∫ z, (box δ 0 z).re ∂μ) =
        (∫ z, box δ 0 z ∂μ).re from integral_re hb,box_mean hd hu]
    simp
  rw [← little,coeff,fourierCoeff]
  refine (integral_mono (hb.re.const_mul (1/2:ℝ)) hi.re ?_).trans_eq (integral_re hi)
  intro z
  change (1/2:ℝ) * (box δ 0 z).re ≤ (fourier (-1) z • box δ 0 z).re
  rw [box,neg_zero]
  by_cases hz : z ∈ Metric.closedBall 0 δ
  · rw [indicator_of_mem hz,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    have hh := Metric.mem_closedBall.mp hz
    rw [dist_zero_right] at hh
    exact mul_le_mul_of_nonneg_right (arc_cos (hh.trans hu)) (by positivity)
  · simp [indicator_of_notMem hz]

theorem weight_first (hd : 0 < δ) (hu : δ ≤ 1) : 0 < weight δ 1 := by
  have h : coeff δ 1 ≠ 0 := by
    intro he
    have hh := box_first hd hu
    rw [he,Complex.zero_re] at hh
    norm_num at hh
  exact pow_pos (norm_pos_iff.mpr h) _

def window (t : ℝ) (n : ℤ) : ℝ := Real.sinc (|(n:ℝ)| * t)

theorem window_le (t : ℝ) (n : ℤ) : |window t n| ≤ 1 := Real.abs_sinc_le_one _

theorem window_one (hd : 0 < δ) (hu : δ ≤ 1) : 0 < window δ 1 := by
  simp only [window,Int.cast_one,abs_one,one_mul,Real.sinc_of_ne_zero hd.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.two_le_pi])) hd

theorem window_decay (hd : 0 < δ) (n : ℤ) :
    |(n:ℝ)| * |window δ n| ≤ δ⁻¹ := by
  by_cases h : (n:ℝ) = 0
  · simp [h,hd.le]
  have hp := abs_pos.mpr h
  rw [window,Real.sinc_of_ne_zero (mul_pos hp hd).ne',abs_div,abs_of_pos (mul_pos hp hd)]
  calc
    _ ≤ |(n:ℝ)| * (1 / (|(n:ℝ)| * δ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity))
        hp.le
    _ = _ := by field_simp

#print axioms box_first
#print axioms weight_first
#print axioms window_one
#print axioms window_decay
end ADM.Slice.Tidal.Smear
