import TensorCubicWindow

/-! # Repeated integration by parts in proper time with the conformal phase -/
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

theorem Bump.transfer (h : Bump s t f) (c S : ℝ) :
    test s t c S f * ((S:ℂ)*Complex.I) = -test s t c S (deriv (Window.raise c f)) := by
  have hu := h.raise c
  have hv : Continuous (fun r : ℝ => oscillation c S r * ((S:ℂ)*Complex.I/size c r)) :=
    (oscillation_cont c S).mul (continuous_const.div (size_smooth c).continuous
      (fun r => Complex.ofReal_ne_zero.mpr (size_pos c r).ne'))
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=s) (b:=t) hu.regular.continuous.continuousOn
    (oscillation_cont c S).continuousOn
    (fun r _ => ((contDiff_infty_iff_deriv.mp hu.regular).1 r).hasDerivAt)
    (fun r _ => oscillation_rate c S r)
    (hu.slope.regular.continuous.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  rw [hu.right.eq_of_nhds,hu.left.eq_of_nhds,Pi.zero_apply,Pi.zero_apply,
    zero_mul,zero_mul,sub_zero,zero_sub] at eq
  unfold test
  rw [← eq,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Window.raise]
  have := Complex.ofReal_ne_zero.mpr (size_pos c r).ne'
  field_simp

theorem Bump.rapid (h : Bump s t f) (c : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, 0 < S → ‖test s t c S f‖ * S^m ≤ C := by
  induction m generalizing f with
  | zero =>
      obtain ⟨C,p,b⟩ := h.bounded c
      exact ⟨C,p,fun S _ => by simpa using b S⟩
  | succ m ih =>
      obtain ⟨C,p,b⟩ := ih (h.raise c).slope
      refine ⟨C,p,fun S hS => ?_⟩
      have e := congrArg norm (h.transfer c S)
      rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hS,norm_neg] at e
      rw [pow_succ',← mul_assoc,e]
      exact b _ hS

#print axioms Bump.transfer
#print axioms Bump.rapid

end Window

end ADM.Quantum.HJ.TensorCubic
