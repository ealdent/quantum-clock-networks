import RadialTTOrbit

/-! # Equivalence of the radial and Lorentzian equations, including the canonical sign -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

open Flow
variable {c : ℝ} {F : ℂ → ℂ}

def Canonical (c k : ℝ) (F : ℂ → ℂ) :=
  ∀ t : ℝ, HasDerivAt (position c F) (2*momentum c F t / (size c t:ℂ)^3) t ∧
    HasDerivAt (momentum c F) (-((size c t:ℂ)*k^2*position c F t/2)) t

theorem residual (hc : c ≠ 0) (k : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    radial k F (path c t) = path c t *
      (deriv (deriv F) (path c t) + 2*Complex.I*(hubble c:ℂ)*size c t*deriv F (path c t)
       - (k:ℂ)^2*position c F t) := by
  have h : path c t * (2*Complex.I*(hubble c:ℂ)*size c t) = -2 := by
    have n := rate_ne hc
    have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
    rw [path,point]
    field_simp
    ring_nf
    rw [Complex.I_sq]
  rw [radial,position]
  linear_combination -deriv F (path c t)*h

theorem canonical_iff (hc : c ≠ 0) (hf : AnalyticOnNhd ℂ F univ) :
    Canonical c k F ↔ ∀ t, radial k F (path c t) = 0 := by
  apply forall_congr'
  intro t
  rw [and_iff_right (position_rate hc hf t),residual hc,mul_eq_zero,
    or_iff_right (show path c t ≠ 0 from point_ne hc (size_pos c t)),sub_eq_zero]
  have u := momentum_rate hc hf t
  constructor
  · intro h
    have e := u.unique h
    apply mul_left_cancel₀ (show -(size c t:ℂ)/2 ≠ 0 from
      div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (size_pos c t).ne')) (by norm_num))
    rw [e]
    ring
  · intro h
    convert u using 1
    rw [h]
    ring

theorem phase_ratio (hc : c ≠ 0) (F : ℂ → ℂ) (t : ℝ) :
    Complex.I * momentum c F t / position c F t = transfer c (size c t) F := by
  have n := rate_ne hc
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  rw [momentum,position,transfer,normal,path,point,div_pow,Complex.I_sq]
  by_cases h : F (Complex.I / ((hubble c:ℂ)*size c t)) = 0
  · rw [h,mul_zero,div_zero,div_zero,zero_div]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms canonical_iff
#print axioms phase_ratio

end ADM.Quantum.HJ.RadialTT
