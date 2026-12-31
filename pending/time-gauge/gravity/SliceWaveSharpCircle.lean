import Mathlib.Analysis.Fourier.AddCircle
import SliceSiteGrid
/-! # Normalized compact box smearing on a circle of period 2π -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open AddCircle
abbrev CircleT := AddCircle (2*π)
instance circlePeriod : Fact (0 < 2*π) := ⟨by positivity⟩
abbrev μ : Measure CircleT := haarAddCircle
abbrev Line := Lp ℂ 2 μ
variable {δ : ℝ}

def box (δ : ℝ) (x : CircleT) : CircleT → ℂ :=
  (Metric.closedBall (-x) δ).indicator (fun _ => ((π / δ : ℝ) : ℂ))

theorem mem_box (δ : ℝ) (x : CircleT) : MemLp (box δ x) 2 μ :=
  MemLp.indicator measurableSet_closedBall (memLp_const _)

def smeared (δ : ℝ) (x : CircleT) : Line := (mem_box δ x).toLp _

theorem smeared_ae (δ : ℝ) (x : CircleT) : ⇑(smeared δ x) =ᵐ[μ] box δ x :=
  (mem_box δ x).coeFn_toLp

theorem box_shift (δ : ℝ) (x z : CircleT) : box δ x z = box δ 0 (z+x) := by
  simp only [box,indicator,Metric.mem_closedBall,dist_eq_norm,neg_zero,sub_neg_eq_add,sub_zero]

theorem box_mass (hd : 0 < δ) (hu : δ ≤ 1) :
    μ.real (Metric.closedBall 0 δ) = δ / π := by
  have he := AddCircle.volume_closedBall (2*π) (x:=0) δ
  rw [min_eq_right (by linarith [Real.two_le_pi]),volume_eq_smul_haarAddCircle,
    Measure.smul_apply,smul_eq_mul] at he
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  rw [Measure.real_def,eq_div_iff Real.pi_pos.ne']
  change _ = 2*δ at h
  unfold μ
  linarith only [h]

theorem box_mean (hd : 0 < δ) (hu : δ ≤ 1) :
    (∫ z, box δ 0 z ∂μ) = 1 := by
  rw [box,neg_zero,integral_indicator_const _ measurableSet_closedBall,
    box_mass hd hu,Complex.real_smul,← Complex.ofReal_mul]
  rw [div_mul_div_cancel₀ Real.pi_pos.ne',div_self hd.ne',Complex.ofReal_one]

theorem box_sq (hd : 0 < δ) (hu : δ ≤ 1) :
    (∫ z, ‖smeared δ 0 z‖ ^ 2 ∂μ) = π / δ := by
  have he : (fun z => ‖smeared δ 0 z‖ ^ 2) =ᵐ[μ]
      (Metric.closedBall 0 δ).indicator (fun _ => (π/δ)^2) := by
    filter_upwards [smeared_ae δ 0] with z hz
    rw [hz,box,neg_zero]
    simp only [indicator]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · simp
  rw [integral_congr_ae he, integral_indicator_const _ measurableSet_closedBall,
    box_mass hd hu,smul_eq_mul]
  have hπ := Real.pi_pos
  field_simp

def coeff (δ : ℝ) (n : ℤ) : ℂ := fourierCoeff (box δ 0) n

def weight (δ : ℝ) (n : ℤ) : ℝ := ‖coeff δ n‖^2

theorem coeff_zero (hd : 0 < δ) (hu : δ ≤ 1) : coeff δ 0 = 1 := by
  simp only [coeff,fourierCoeff,neg_zero,fourier_zero,one_smul,box_mean hd hu]

theorem coeff_bound (hd : 0 < δ) (hu : δ ≤ 1) (n : ℤ) : ‖coeff δ n‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have he : (fun z : CircleT => ‖fourier (-n) z • box δ 0 z‖) =
      (Metric.closedBall 0 δ).indicator (fun _ => π/δ) := by
    funext z
    rw [norm_smul,show ‖fourier (-n) z‖ = 1 from Circle.norm_coe _,one_mul]
    rw [box,neg_zero]
    simp only [indicator]
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    · simp
  rw [he,integral_indicator_const _ measurableSet_closedBall,box_mass hd hu,smul_eq_mul]
  have hπ := Real.pi_pos
  field_simp

theorem coeff_neg (δ : ℝ) (n : ℤ) : coeff δ (-n) = conj (coeff δ n) := by
  rw [coeff,coeff,fourierCoeff,fourierCoeff,← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  have he : conj (box δ 0 z) = box δ 0 z := by
    simp only [box,indicator]
    split <;> simp
  rw [neg_neg,fourier_neg,smul_eq_mul,smul_eq_mul,map_mul,starRingEnd_self_apply,he]

theorem weight_neg (δ : ℝ) (n : ℤ) : weight δ (-n) = weight δ n := by
  rw [weight,weight,coeff_neg,RCLike.norm_conj]

theorem weight_pos (δ : ℝ) (n : ℤ) : 0 ≤ weight δ n := sq_nonneg _

theorem weight_zero (hd : 0 < δ) (hu : δ ≤ 1) : weight δ 0 = 1 := by
  rw [weight,coeff_zero hd hu,norm_one,one_pow]

theorem weight_le (hd : 0 < δ) (hu : δ ≤ 1) (n : ℤ) : weight δ n ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (coeff_bound hd hu n)

#print axioms coeff_zero
#print axioms coeff_bound
#print axioms weight_neg
#print axioms box_sq
end ADM.Slice.WaveSharp
