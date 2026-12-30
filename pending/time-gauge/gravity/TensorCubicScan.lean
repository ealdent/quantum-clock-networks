import TensorCubicPacket
import Mathlib.Analysis.Calculus.ParametricIntegral
import WindowSampling
import WindowMoments

/-! # Derivatives of a compact response at arbitrary real frequency -/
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

open MeasureTheory

def time (c r : ℝ) := (12:ℂ)*Complex.I*eta c r

theorem eta_cont (c : ℝ) : Continuous (eta c) :=
  continuous_iff_continuousAt.mpr fun r => (eta_deriv c r).continuousAt

theorem time_cont (c : ℝ) : Continuous (time c) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (eta_cont _))

def transform (s t c : ℝ) (f : ℝ → ℂ) (x : ℝ) := test s t c (12*x) f

theorem osc_diff (c r x : ℝ) : HasDerivAt (fun y => oscillation c (12*y) r)
    (time c r * oscillation c (12*x) r) x := by
  convert ((((hasDerivAt_id' x).const_mul (12:ℝ)).mul_const (eta c r)).ofReal_comp.mul_const
    Complex.I).cexp using 1
  unfold time oscillation
  push_cast
  ring

theorem transform_deriv (hst : s ≤ t) (hf : Continuous f) (c x : ℝ) :
    HasDerivAt (transform s t c f) (transform s t c (fun r => f r * time c r) x) x := by
  let G (y r : ℝ) := f r * oscillation c (12*y) r
  let D (y r : ℝ) := f r * time c r * oscillation c (12*y) r
  have gh (y : ℝ) : Continuous (G y) := hf.mul (oscillation_cont _ _)
  have dh (y : ℝ) : Continuous (D y) := (hf.mul (time_cont c)).mul (oscillation_cont _ _)
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Ioc s t)) (x₀ := x) (F := G) (F' := D)
    (bound := fun r => ‖f r * time c r‖) zero_lt_one
    (Eventually.of_forall fun y => (gh y).aestronglyMeasurable) (gh x).integrableOn_Ioc
    (dh x).aestronglyMeasurable (Eventually.of_forall fun r y _ =>
      (show ‖D y r‖ ≤ ‖f r*time c r‖ by unfold D; rw [norm_mul,oscillation_norm,mul_one]))
    ((hf.mul (time_cont c)).norm.integrableOn_Ioc) (Eventually.of_forall fun r y _ =>
      by simpa only [D,G,mul_assoc] using (osc_diff c r y).const_mul (f r))
  have he : transform s t c f = fun y => ∫ r in Ioc s t, G y r := by
    funext y
    rw [transform,test,intervalIntegral.integral_of_le hst]
  rw [he,transform,test,intervalIntegral.integral_of_le hst]
  exact e.2

theorem iterates (hst : s ≤ t) (hf : Continuous f) (c : ℝ) (n : ℕ) :
    iteratedDeriv n (transform s t c f) =
      transform s t c (fun r => f r * (time c r)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    simpa only [pow_succ,← mul_assoc] using (transform_deriv hst
      (hf.mul ((time_cont c).pow n)) c x).deriv

theorem smooth (hst : s ≤ t) (hf : Continuous f) (c : ℝ) :
    ContDiff ℝ ∞ (transform s t c f) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iterates hst hf]
  exact fun x => (transform_deriv hst (hf.mul ((time_cont c).pow _)) c x).differentiableAt

#print axioms transform_deriv
#print axioms iterates
#print axioms smooth

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
