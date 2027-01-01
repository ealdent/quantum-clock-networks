import SliceHardyBudgetOrbit

/-! # First and second moments, centered energy displacement, and dilation -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable (x : ↥(GroupLaw.domain flow))

def energyMean : ℝ := (⟪x.val,energy flow x⟫_ℂ).re

def energySpread : ℝ := ‖energy flow x - (energyMean x : ℂ) • x.val‖

theorem second_moment :
    Integrable (fun r : ℝ => r^2 * ‖fourier (embed x.val) r‖^2) volume ∧
    (∫ r : ℝ, r^2 * ‖fourier (embed x.val) r‖^2) = ‖energy flow x‖^2 := by
  have h : (fun r : ℝ => ‖fourier (embed (energy flow x)) r‖^2) =ᵐ[volume]
      (fun r : ℝ => r^2 * ‖fourier (embed x.val) r‖^2) := by
    filter_upwards [energy_fourier x] with r hr
    rw [hr,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact ⟨(fourier_mass _).1.congr h,(integral_congr_ae h.symm).trans (fourier_mass _).2⟩

theorem squared_defect (hn : ‖x.val‖ = 1) (e : ℝ) :
    ‖energy flow x - (e:ℂ) • x.val‖^2 =
      ‖energy flow x‖^2 - 2 * e * energyMean x + e^2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    hn,mul_one,sq_abs,inner_smul_left,Complex.conj_ofReal,RCLike.re_to_complex,Complex.re_ofReal_mul]
  unfold energyMean
  ring

theorem energySpread_sq (hn : ‖x.val‖ = 1) :
    (energySpread x)^2 = ‖energy flow x‖^2 - (energyMean x)^2 := by
  rw [energySpread,squared_defect x hn]
  ring

theorem rescaled_spread {T : ℝ} (hT : 0 < T) :
    energySpread (rescaled hT x) = energySpread x / T := by
  have hm : energyMean (rescaled hT x) = energyMean x / T := rescaled_mean hT x
  have he : energy flow (rescaled hT x) -
      (energyMean (rescaled hT x) : ℂ) • (rescaled hT x).val =
      (1/T) • resize hT (energy flow x - (energyMean x : ℂ) • x.val) := by
    rw [rescaled_energy,hm,show (rescaled hT x).val = resize hT x.val from rfl,
      map_sub,map_smul,smul_sub,← Complex.coe_smul,← Complex.coe_smul,
      smul_smul,← Complex.ofReal_mul,one_div,inv_mul_eq_div]
  rw [energySpread,he,norm_smul,LinearIsometry.norm_map,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hT),energySpread,one_div,div_eq_inv_mul]

#print axioms second_moment
#print axioms squared_defect
#print axioms energySpread_sq
#print axioms rescaled_spread

end ADM.Slice.Hardy
