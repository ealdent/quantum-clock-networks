import ModularTime.AreaEarlyFit

/-! Finite integral of the squared cross moment. A sum over *all*
resolvable modes at one time then costs at most a constant times
inverse area, uniformly in the competing later time. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology Cov
set_option maxHeartbeats 1650000

def raw (x : ℝ) := response (log x)
def costMass := ∫ x in Ioi (0:ℝ), raw x^2

theorem raw_mono : AntitoneOn raw (Ioi 0) := by
  intro x hx y _ h
  exact response_anti.antitone (log_le_log hx h)

theorem raw_pos (x : ℝ) : 0 < raw x := response_pos _

theorem response_bound (u : ℝ) : exp u*response u ≤ 1/2 := by
  have hi := mult_int weight_cont (fun v => ⟨(weight_pos v).le,weight_le v⟩) u
  have he : (∫ v in Ioi (0:ℝ), weight (ratio u v)*bessel v) ≤
      ∫ v in Ioi (0:ℝ), bessel v := by
    apply integral_mono_ae hi bessel_int
    filter_upwards with v
    exact mul_le_of_le_one_left (integral_nonneg fun t => (exp_pos _).le) (weight_le _)
  rw [weight_scale,bessel_mass.2] at he
  unfold response cross
  apply le_of_mul_le_mul_left _ pi_pos
  convert he using 1 <;> field_simp

theorem raw_high {x : ℝ} (hx : 0 < x) : raw x ≤ 1/x := by
  have h := response_bound (log x)
  rw [exp_log hx] at h
  rw [raw,le_div_iff₀ hx]
  linarith only [h]

theorem raw_low {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    raw x ≤ 4*exp (log x*(-1/4)) := by
  have h : response (log x)-response 0 ≤ 0-log x := by
    rcases (log_nonpos hx.le hu).eq_or_lt with he|hl
    · rw [he];simp
    have hs := slope_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (exp_pos (log x)).le)
      (exp_pos (log x)).le
    rw [slope_zero] at hs
    have hr : 2/π ≤ 1 := (div_le_one pi_pos).mpr two_le_pi
    exact (response_secant hl).2.trans (mul_le_of_le_one_left (sub_nonneg.mpr hl.le)
      (hs.trans hr))
  have hb := response_bound 0
  rw [exp_zero,one_mul] at hb
  unfold raw
  linarith only [h,hb,add_one_le_exp (log x*(-1/4))]

theorem raw_square : IntegrableOn (fun x => raw x^2) (Ioi 0) := by
  have hm : Measurable (fun x => raw x^2) :=
    ((continuous_iff_continuousAt.mpr (fun u => (response_deriv u).continuousAt)).measurable.comp
      measurable_log).pow_const (2:ℕ)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union]
  constructor
  · have hi := (intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=1)
      (by norm_num : (-1:ℝ) < -1/2)).1.const_mul (16:ℝ)
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    have hx' : 0 < x := hx.1
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),rpow_def_of_pos hx']
    apply (pow_le_pow_left₀ (raw_pos _).le (raw_low hx' hx.2) 2).trans
    rw [mul_pow,← exp_nat_mul]
    exact le_of_eq (by ring_nf)
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    zero_lt_one).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),rpow_neg hx'.le,rpow_two,← inv_pow,← one_div]
  exact pow_le_pow_left₀ (raw_pos _).le (raw_high hx') _

end ModularTime.Gowdy.Early
