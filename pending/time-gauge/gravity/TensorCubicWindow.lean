import TensorCubicInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Smooth windows and the nonstationary conformal phase -/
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

def oscillation (c S t : ℝ) := Complex.exp ((S * eta c t:ℝ) * Complex.I)
def test (s t c S : ℝ) (f : ℝ → ℂ) := ∫ r in s..t, f r * oscillation c S r

theorem oscillation_norm (c S t : ℝ) : ‖oscillation c S t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillation_rate (c S t : ℝ) : HasDerivAt (oscillation c S)
    (oscillation c S t * ((S:ℂ)*Complex.I/size c t)) t := by
  convert (((eta_deriv c t).const_mul S).ofReal_comp.mul_const Complex.I).cexp using 1
  unfold oscillation
  push_cast
  ring

theorem oscillation_cont (c S : ℝ) : Continuous (oscillation c S) :=
  continuous_iff_continuousAt.mpr fun t => (oscillation_rate c S t).continuousAt

theorem size_smooth (c : ℝ) : ContDiff ℝ ∞ (fun t => (size c t:ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (size c) by unfold size; fun_prop)

structure Bump (s t : ℝ) (f : ℝ → ℂ) : Prop where
  regular : ContDiff ℝ ∞ f
  left : f =ᶠ[𝓝 s] 0
  right : f =ᶠ[𝓝 t] 0

theorem Bump.mul {g : ℝ → ℂ} (h : Bump s t f) (hg : ContDiff ℝ ∞ g) :
    Bump s t (fun x => f x * g x) := by
  refine ⟨h.regular.mul hg,?_,?_⟩
  · filter_upwards [h.left] with x hx
    rw [hx,Pi.zero_apply,zero_mul]
  · filter_upwards [h.right] with x hx
    rw [hx,Pi.zero_apply,zero_mul]

theorem Bump.slope (h : Bump s t f) : Bump s t (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.regular).2,?_,?_⟩
  · simpa using h.left.deriv
  · simpa using h.right.deriv

def raise (c : ℝ) (f : ℝ → ℂ) (r : ℝ) := f r * size c r

theorem Bump.raise (h : Bump s t f) (c : ℝ) : Bump s t (Window.raise c f) :=
  h.mul (size_smooth c)

theorem Bump.bounded (h : Bump s t f) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : ℝ, ‖test s t c S f‖ ≤ C := by
  obtain ⟨M,m⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    h.regular.continuous.continuousOn
  refine ⟨|M| * |t-s|,by positivity,fun S => ?_⟩
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_mul,oscillation_norm,mul_one]
  exact (m x (uIoc_subset_uIcc hx)).trans (le_abs_self _)

#print axioms oscillation_rate
#print axioms Bump.slope
#print axioms Bump.bounded

end Window

end ADM.Quantum.HJ.TensorCubic
