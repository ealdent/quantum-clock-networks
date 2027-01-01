import GowdyVolumeCompressResponse

/-! # A normalized pair supported on opposite half-lines -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

def wave (k : ℝ) : ℂ :=
  (Ioi (0:ℝ)).indicator (fun t : ℝ => Complex.exp ((-1/2:ℂ) * t)) k

theorem wave_int : Integrable wave := by
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (a := -1/2) (by norm_num) 0)

theorem wave_norm_sq :
    (fun k => ‖wave k‖^2) = (Ioi (0:ℝ)).indicator (fun k => Real.exp (-k)) := by
  funext k
  unfold wave
  by_cases h : k ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,Complex.norm_exp,sq,← Real.exp_add]
    congr 1
    norm_num
    ring
  rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero,zero_pow (by decide)]

theorem wave_mem : MemLp wave 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm wave_int.1,wave_norm_sq,
    integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_neg_Ioi 0

def pulse : Weyl.H := wave_mem.toLp wave

theorem pulse_ae : ⇑pulse =ᵐ[volume] wave := wave_mem.coeFn_toLp

theorem pulse_norm : ‖pulse‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← integral_norm_sq,one_pow]
  have e : (fun k => ‖pulse k‖^2) =ᵐ[volume] fun k => ‖wave k‖^2 :=
    pulse_ae.mono fun _ hk => by simp only [hk]
  rw [integral_congr_ae e,wave_norm_sq,integral_indicator measurableSet_Ioi,
    integral_exp_neg_Ioi_zero]

theorem pulse_int : Integrable (⇑pulse) := wave_int.congr pulse_ae.symm

theorem integralF_pulse (q : ℝ) : Weyl.integralF pulse q = response q := by
  have e : (fun k => Weyl.phase (-q*k) * pulse k) =ᵐ[volume]
      (Ioi (0:ℝ)).indicator (fun k => Complex.exp (-den q * k)) := by
    filter_upwards [pulse_ae] with k hk
    rw [hk,wave]
    by_cases h : k ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h,indicator_of_mem h,Weyl.phase,← Complex.exp_add]
      congr 1
      unfold den
      push_cast
      ring
    rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have h : (-den q).re < 0 := by norm_num [den]
  rw [Weyl.integralF,integral_congr_ae e,integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi h,response,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
    neg_div_neg_eq,one_div]

theorem fourier_pulse : ⇑(Weyl.fourier pulse) =ᵐ[volume] response :=
  fourier_formula pulse_int response_mem integralF_pulse

def mirror : Weyl.H :=
  Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) pulse

theorem mirror_ae : ⇑mirror =ᵐ[volume] fun k => pulse (-k) :=
  Lp.coeFn_compMeasurePreserving pulse (Measure.measurePreserving_neg volume)

theorem mirror_norm : ‖mirror‖ = 1 :=
  (Lp.norm_compMeasurePreserving pulse (Measure.measurePreserving_neg volume)).trans pulse_norm

theorem integralF_mirror (q : ℝ) : Weyl.integralF mirror q = response (-q) := by
  rw [← integralF_pulse,Weyl.integralF,Weyl.integralF]
  congr 1
  rw [← integral_neg_eq_self (fun k : ℝ => Weyl.phase (- -q*k) * pulse k)]
  apply integral_congr_ae
  filter_upwards [mirror_ae] with k hk
  rw [hk,neg_neg,mul_neg,neg_mul]

theorem fourier_mirror : ⇑(Weyl.fourier mirror) =ᵐ[volume] fun q => response (-q) :=
  fourier_formula (pulse_int.comp_neg.congr mirror_ae.symm)
    (response_mem.comp_measurePreserving (Measure.measurePreserving_neg volume)) integralF_mirror

#print axioms wave
#print axioms wave_int
#print axioms wave_norm_sq
#print axioms wave_mem
#print axioms pulse
#print axioms pulse_ae
#print axioms pulse_norm
#print axioms pulse_int
#print axioms integralF_pulse
#print axioms fourier_pulse
#print axioms mirror
#print axioms mirror_ae
#print axioms mirror_norm
#print axioms integralF_mirror
#print axioms fourier_mirror

end ADM.Gowdy.VolumeCompress
