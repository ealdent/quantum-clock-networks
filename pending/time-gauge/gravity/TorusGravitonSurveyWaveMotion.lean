import TorusGravitonSurveyWaveMode

/-! # The actual signed Riccati equation at every launch time -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Real (exp sin cos)
open Edge (aa bb cc dd angle)
set_option maxHeartbeats 1200000

variable {k : ℝ}

theorem diskQ_deriv (hk : k ≠ 0) (x t : ℝ) :
    HasDerivAt (diskQ k x) ((k:ℂ) * exp (-3*t) * diskP k x t) t := by
  have h₁ := Edge.position_deriv hk x t 1 0
  have h₂ := Edge.position_deriv hk x t 0 1
  simp only [mul_zero,mul_one,add_zero,zero_add] at h₁ h₂
  refine (h₁.ofReal_comp.add (h₂.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
  simp only [diskP,Complex.ofReal_mul]
  ring

theorem diskP_deriv (hk : k ≠ 0) (x t : ℝ) :
    HasDerivAt (diskP k x) (-(k:ℂ) * exp t * diskQ k x t) t := by
  have h₁ := Edge.momentum_deriv hk x t 1 0
  have h₂ := Edge.momentum_deriv hk x t 0 1
  simp only [mul_zero,mul_one,add_zero,zero_add] at h₁ h₂
  refine (h₁.ofReal_comp.add (h₂.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
  simp only [diskQ,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem disk_num_deriv (hk : k ≠ 0) (x t : ℝ) :
    HasDerivAt (diskNum k x)
      (-Complex.I * ((A k t:ℂ) * diskNum k x t + (B k t:ℂ) * diskDen k x t)) t := by
  refine ((diskQ_deriv hk x t).add ((diskP_deriv hk x t).const_mul Complex.I)).congr_deriv ?_
  simp only [diskNum,diskDen,A,B,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination ((k:ℂ) * exp (-3*t) * diskP k x t) * Complex.I_sq

theorem disk_den_deriv (hk : k ≠ 0) (x t : ℝ) :
    HasDerivAt (diskDen k x)
      (Complex.I * ((A k t:ℂ) * diskDen k x t + (B k t:ℂ) * diskNum k x t)) t := by
  refine ((diskQ_deriv hk x t).sub ((diskP_deriv hk x t).const_mul Complex.I)).congr_deriv ?_
  simp only [diskNum,diskDen,A,B,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination ((k:ℂ) * exp (-3*t) * diskP k x t) * Complex.I_sq

theorem disk_motion (hk : k ≠ 0) (x t : ℝ) :
    HasDerivAt (disk k x)
      (-Complex.I * (2*(A k t:ℂ)*disk k x t + (B k t:ℂ)*(1+(disk k x t)^2))) t := by
  have hd := disk_den_ne hk x t
  refine ((disk_num_deriv hk x t).div (disk_den_deriv hk x t) hd).congr_deriv ?_
  rw [disk_eq]
  field_simp
  ring

#print axioms diskQ_deriv
#print axioms diskP_deriv
#print axioms disk_motion

end ADM.Quantum.Osgood.Pair.Survey
