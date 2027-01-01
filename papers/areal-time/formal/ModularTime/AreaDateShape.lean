import ModularTime.AreaDateWindow

/-! The interior cosine joined to exponential tails. The two integrals on the
positive half line are in distance from the nearest endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

open MeasureTheory
variable {b : ℝ}

def coreMass (b : ℝ) := ∫ u in (-1:ℝ)..1, cos (b*u)^2
def corePower (b : ℝ) := ∫ u in (-1:ℝ)..1, (-b*sin (b*u))^2
def tailMass (b : ℝ) := 2*∫ u in Set.Ioi (0:ℝ), (cos b*exp (-(b*tan b)*u))^2
def tailPower (b : ℝ) := 2*∫ u in Set.Ioi (0:ℝ),
  (-(b*tan b)*(cos b*exp (-(b*tan b)*u)))^2

theorem core_mass (hb : b ∈ interiorBand) :
    coreMass b = 1+sin b*cos b/b := by
  have hp := left_pos hb
  rw [coreMass,intervalIntegral.integral_comp_mul_left
    (fun x => cos x^2) hp.ne',integral_cos_sq,mul_neg_one,mul_one,cos_neg,
    sin_neg,smul_eq_mul]
  field_simp
  ring

theorem core_power (hb : b ∈ interiorBand) :
    corePower b = b^2-b*sin b*cos b := by
  have hp := left_pos hb
  unfold corePower
  simp_rw [mul_pow,neg_sq]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
    (fun x => sin x^2) hp.ne',integral_sin_sq,mul_neg_one,mul_one,cos_neg,
    sin_neg,smul_eq_mul]
  field_simp
  ring

theorem tails_mass (hb : b ∈ interiorBand) :
    tailMass b = cos b^2/(b*tan b) := by
  have hp := left_pos hb
  have ht := tan_pos_of_pos_of_lt_pi_div_two hb.1 hb.2
  have hn : -2*(b*tan b) < 0 := by linarith only [mul_pos hp ht]
  have he (u : ℝ) : (cos b*exp (-(b*tan b)*u))^2 =
      cos b^2*exp (-2*(b*tan b)*u) := by
    rw [mul_pow,pow_two (exp _),← exp_add]
    congr 2
    ring
  unfold tailMass
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_Ioi hn,mul_zero,exp_zero]
  field_simp

theorem tails_power (hb : b ∈ interiorBand) :
    tailPower b = b*sin b*cos b := by
  have he : tailPower b = (b*tan b)^2*tailMass b := by
    unfold tailPower tailMass
    simp_rw [mul_pow (-(b*tan b)),neg_sq,integral_const_mul]
    ring
  rw [he,tails_mass hb,tan_eq_sin_div_cos]
  have := left_pos hb
  have := cosine_pos hb
  have := sine_pos hb
  field_simp

theorem wave_mass (hb : b ∈ interiorBand) :
    coreMass b + tailMass b = denominator b/b^2 := by
  have hp := left_pos hb
  have hs := sine_pos hb
  have hc := cosine_pos hb
  rw [core_mass hb,tails_mass hb,tan_eq_sin_div_cos,denominator]
  field_simp
  linear_combination cos b * sin_sq_add_cos_sq b

theorem wave_power (hb : b ∈ interiorBand) :
    corePower b + tailPower b = b^2 := by
  rw [core_power hb,tails_power hb]
  ring

end ModularTime.Gowdy.HistoryReader.Date
