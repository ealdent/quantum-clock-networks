import TensorCubicEntire

/-! # Multiplication by frequency as a local operation on the window -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

namespace Scan

variable {g : ℝ → ℂ}

def D (c : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ := deriv (Window.raise c f) r * Complex.I

theorem D_bump (h : Bump s t f) (c : ℝ) : Bump s t (D c f) :=
  (h.raise c).slope.mul contDiff_const

theorem D_freq (h : Bump s t f) (c x : ℝ) :
    test s t c x (D c f) = (x:ℂ) * test s t c x f := by
  have e : test s t c x (D c f) = test s t c x (deriv (Window.raise c f)) * Complex.I := by
    rw [test,test,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [D]
    ring
  rw [e,show test s t c x (deriv (Window.raise c f)) =
    -(test s t c x f * (x * Complex.I)) from neg_eq_iff_eq_neg.mp (h.transfer c x).symm]
  linear_combination -((x:ℂ)*test s t c x f) * Complex.I_sq

def J (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) :=
  ∫ r in s..t, f r * (eta c r : ℂ)^n

theorem eta_power (c r : ℝ) (n : ℕ) :
    HasDerivAt (fun x => (eta c x:ℂ)^(n+1)) (((n:ℂ)+1) * (eta c r:ℂ)^n / size c r) r := by
  convert (eta_deriv c r).ofReal_comp.pow (n+1) using 1
  rw [Nat.add_sub_cancel]
  push_cast
  ring

theorem D_J (h : Bump s t f) (c : ℝ) (n : ℕ) :
    J s t c (D c f) (n+1) = -Complex.I*((n:ℂ)+1)* J s t c f n := by
  have u := h.raise c
  have hu := u.slope.regular.continuous
  have hv : Continuous (fun x => (eta c x:ℂ)) := Complex.continuous_ofReal.comp (eta_cont _)
  have hd : Continuous (fun r => ((n:ℂ)+1)*(eta c r:ℂ)^n/size c r) :=
    (continuous_const.mul (hv.pow _)).div (size_smooth c).continuous
      (fun r => Complex.ofReal_ne_zero.mpr (size_pos c r).ne')
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a:=s) (b:=t)
    u.regular.continuous.continuousOn (hv.pow (n+1)).continuousOn
    (fun r _ => ((contDiff_infty_iff_deriv.mp u.regular).1 r).hasDerivAt)
    (fun r _ => eta_power c r n) (hu.intervalIntegrable _ _) (hd.intervalIntegrable _ _)
  rw [u.right.eq_of_nhds,u.left.eq_of_nhds,Pi.zero_apply,Pi.zero_apply,zero_mul,zero_mul,
    sub_zero,zero_sub] at e
  have fe : J s t c (D c f) (n+1) =
      Complex.I * ∫ r in s..t, deriv (Window.raise c f) r * (eta c r:ℂ)^(n+1) := by
    rw [J,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [D]
    ring
  rw [fe,neg_eq_iff_eq_neg.mp e.symm,J,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Window.raise]
  have := Complex.ofReal_ne_zero.mpr (size_pos c r).ne'
  field_simp

#print axioms D_freq
#print axioms D_J

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
