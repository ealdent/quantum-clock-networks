import GowdyCrossFoldBase

/-! # Exact conserved charges and acceleration at the resting slice -/
noncomputable section
namespace ADM.Gowdy.Cross.Fold
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Set Cauchy Noether
open Canonical (secondOriginal slice_trace develop)
variable {A B C m : ℝ} {φ ψ γ : Field}

/-- Four moments used by the charge and acceleration integrals. -/
theorem integral_modes (a b c d : ℝ) :
    (∫ x in 0..2*π, a*sin x^2 + b*cos x^2 + c*sin x + d) = π*(a+b+2*d) := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,
    integral_sin_sq,integral_cos_sq,integral_sin,sin_zero,sin_two_pi,cos_zero,cos_two_pi]
  ring

theorem charges (h : Solution A B C m φ ψ γ) (t : ℝ) (ht : 0 < t) :
    N φ ψ t = -(π*A*B) ∧ J φ ψ t = 2*π*C := by
  have hw := h.metric.waves zero_lt_one h.phi h.psi
  rw [N_conserved h.phi h.psi hw h.period_phi h.period_psi zero_lt_one ht,
    J_conserved h.phi h.psi hw h.period_phi h.period_psi zero_lt_one ht,N_eq,J_eq]
  constructor
  · refine Eq.trans ?_ ((integral_modes (-A*B) 0 (-A*C) 0).trans (by ring))
    refine intervalIntegral.integral_congr fun x _ => ?_
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := trace h x
    simp only [weight,h₁,h₂,h₃,h₄,mul_zero,exp_zero]
    ring
  · refine Eq.trans ?_ ((integral_modes 0 0 B C).trans (by ring))
    refine intervalIntegral.integral_congr fun x _ => ?_
    obtain ⟨h₁,_,_,h₄,_⟩ := trace h x
    simp [weight,h₁,h₄]

theorem stationary (h : Solution A B C m φ ψ γ) : deriv (logMean φ) 0 = 0 := by
  rw [(mean_rate h.phi _).deriv,exp_zero]
  simp [circle,Noether.momentum,fun x => (trace h x).2.1]

theorem acceleration (h : Solution A B C m φ ψ γ) :
    deriv (deriv (logMean φ)) 0 = (B^2 - A^2 + 2*C^2)/2 := by
  have hw := h.metric.waves zero_lt_one h.phi h.psi
  rw [← log_one,acceleration_eq h.phi hw h.period_phi zero_lt_one,one_pow,one_mul]
  have he : (∫ x in 0..2*π, weight φ (1,x) * (dt ψ (1,x)^2 - dx ψ (1,x)^2)) =
      π * (B^2 + -(A^2) + 2*C^2) := by
    refine Eq.trans ?_ (integral_modes (B^2) (-(A^2)) (2*B*C) (C^2))
    refine intervalIntegral.integral_congr fun x _ => ?_
    obtain ⟨h₁,_,_,h₄,h₅⟩ := trace h x
    simp only [weight,h₁,h₄,h₅,mul_zero,exp_zero]
    ring
  rw [he]
  field_simp
  ring

#print axioms integral_modes
#print axioms charges
#print axioms stationary
#print axioms acceleration

end ADM.Gowdy.Cross.Fold
