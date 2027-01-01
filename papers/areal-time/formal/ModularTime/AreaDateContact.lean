import ModularTime.AreaDateShape

/-! The affine upper bound touches the normalized cosine-exponential law at
its own derivative norm. It is sharp for arbitrary mixtures at this norm budget. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
variable {b : ℝ}

def rate (b : ℝ) := b^2 / √(denominator b)
def profile (b : ℝ) := (b^2+b*sin b*cos b)/denominator b

theorem rate_eq (hb : b ∈ interiorBand) :
    rate b = halfSlope b*scaleSq b := by
  have hp := slope_positive hb
  have hc := cosine_pos hb
  unfold rate halfSlope scaleSq
  field_simp

theorem rate_pos (hb : b ∈ interiorBand) : 0 < rate b := by
  have hp := slope_positive hb
  have h := left_pos hb
  unfold rate
  positivity

theorem profile_eq (hb : b ∈ interiorBand) :
    profile b = sin b^2+halfSlope b*rate b := by
  have hd := slope_positive hb
  have hs := sine_pos hb
  unfold profile rate halfSlope
  rw [div_mul_div_comm,← pow_two,sq_sqrt hd.le,← sub_eq_iff_eq_add,← sub_div,div_eq_iff hd.ne',
    denominator]
  field_simp
  linear_combination -b^2 * sin_sq_add_cos_sq b

theorem at_rate (hb : b ∈ interiorBand) :
    lineAt b (rate b) = profile b := by
  rw [lineAt,height,profile_eq hb,rate_eq hb]
  ring

theorem trial_attainment (hb : b ∈ interiorBand) :
    coreMass b/(coreMass b + tailMass b) = profile b ∧
    (corePower b + tailPower b)/(coreMass b + tailMass b) = rate b^2 := by
  have hp := left_pos hb
  have hd := slope_positive hb
  rw [wave_mass hb,wave_power hb,core_mass hb,profile,rate,div_pow,sq_sqrt hd.le]
  constructor
  · field_simp
  · field_simp

theorem sharp_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {P D : α → ℝ} (hb : b ∈ interiorBand)
    (h : ∀ᵐ i ∂μ, Trial (P i) (D i) ∧ 0 ≤ D i)
    (hp : Integrable P μ) (hd : Integrable D μ) (hs : (∫ i, D i ∂μ) ≤ rate b) :
    (∫ i, P i ∂μ) ≤ coreMass b/(coreMass b+tailMass b) := by
  rw [(trial_attainment hb).1,← at_rate hb]
  exact trial_mean hb h hp hd hs

end ModularTime.Gowdy.HistoryReader.Date
