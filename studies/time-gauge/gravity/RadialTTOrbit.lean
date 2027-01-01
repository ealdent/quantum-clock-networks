import RadialTTClock

/-! # The canonical tensor equations along imaginary conformal time -/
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

def path (c t : ℝ) := point c (size c t)

def position (c : ℝ) (F : ℂ → ℂ) (t : ℝ) := F (path c t)

def momentum (c : ℝ) (F : ℂ → ℂ) (t : ℝ) :=
  -Complex.I * ((size c t:ℂ)^2) * deriv F (path c t) / 2

def radial (k : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  z * deriv (deriv F) z - 2 * deriv F z - (k:ℂ)^2*z*F z

theorem path_rate (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (path c) (-Complex.I / (size c t:ℂ)) t := by
  have h := rate_ne hc
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  have e := ((size_deriv c t).ofReal_comp.const_mul (hubble c:ℂ))
  convert (hasDerivAt_const t Complex.I).div e (mul_ne_zero h u) using 1
  push_cast
  field_simp
  ring

theorem position_rate (hc : c ≠ 0) (hf : AnalyticOnNhd ℂ F univ) (t : ℝ) :
    HasDerivAt (position c F) (2*momentum c F t / (size c t:ℂ)^3) t := by
  have h := (hf (path c t) (mem_univ _)).differentiableAt.hasDerivAt.comp t (path_rate hc t)
  convert h using 1
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  rw [momentum]
  field_simp

theorem momentum_rate (hc : c ≠ 0) (hf : AnalyticOnNhd ℂ F univ) (t : ℝ) :
    HasDerivAt (momentum c F)
      (-(size c t:ℂ)/2 * (deriv (deriv F) (path c t) +
        2*Complex.I*(hubble c:ℂ)*size c t*deriv F (path c t))) t := by
  have e := (hf.deriv (path c t) (mem_univ _)).differentiableAt.hasDerivAt.comp t (path_rate hc t)
  have d := ((size_deriv c t).ofReal_comp.pow 2).const_mul (-Complex.I)
  convert (d.mul e).div_const 2 using 1
  have u := Complex.ofReal_ne_zero.mpr (size_pos c t).ne'
  simp only [Pi.pow_apply,Function.comp_def,Complex.ofReal_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms path_rate
#print axioms position_rate
#print axioms momentum_rate

end ADM.Quantum.HJ.RadialTT
