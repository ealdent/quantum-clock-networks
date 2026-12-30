import TensorCubicShift
import TensorCubicPulse

/-! # Endpoint traces in the exact conformal-frequency recursion -/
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

namespace Edge
open Scan
variable {r : ℝ}

def edge (c : ℝ) (f : ℝ → ℂ) (r : ℝ) := -Complex.I * (Window.raise c f r)

def ends (s t c X : ℝ) (f : ℝ → ℂ) :=
  edge c f t * oscillation c X t - edge c f s * oscillation c X s

theorem D_smooth (hf : ContDiff ℝ ∞ f) (c : ℝ) : ContDiff ℝ ∞ (Scan.D c f) :=
  (contDiff_infty_iff_deriv.mp (hf.mul (size_smooth c))).2.mul contDiff_const

theorem recursion (hf : ContDiff ℝ ∞ f) (s t c X : ℝ) :
    test s t c X f * X = ends s t c X f + test s t c X (Scan.D c f) := by
  have hu : ContDiff ℝ ∞ (Window.raise c f) := hf.mul (size_smooth c)
  obtain ⟨h₀,h₁⟩ := contDiff_infty_iff_deriv.mp hu
  have hv : Continuous (fun r : ℝ => oscillation c X r * ((X:ℂ)*Complex.I/size c r)) :=
    (oscillation_cont c X).mul (continuous_const.div (size_smooth c).continuous
      (fun r => Complex.ofReal_ne_zero.mpr (size_pos c r).ne'))
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=s) (b:=t) hu.continuous.continuousOn (oscillation_cont c X).continuousOn
    (fun r _ => (h₀ r).hasDerivAt) (fun r _ => oscillation_rate c X r)
    (h₁.continuous.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  have left : test s t c X f * ((X:ℂ) * Complex.I) =
      ∫ r in s..t, Window.raise c f r * (oscillation c X r * ((X:ℂ)*Complex.I/size c r)) := by
    rw [test,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [Window.raise]
    have := Complex.ofReal_ne_zero.mpr (size_pos c r).ne'
    field_simp
  have right : test s t c X (Scan.D c f) = test s t c X (deriv (Window.raise c f)) * Complex.I := by
    rw [test,test,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [Scan.D]
    ring
  rw [eq] at left
  rw [right,ends,edge,edge]
  change test s t c X f * X = _ + (∫ r in s..t,
    deriv (Window.raise c f) r * oscillation c X r) * Complex.I
  linear_combination -Complex.I * left + (test s t c X f * (X:ℂ)) * Complex.I_sq

theorem bounded (hf : ContDiff ℝ ∞ f) (s t c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, ‖test s t c X f‖ ≤ C := by
  obtain ⟨M,m⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨|M| * |t-s|,by positivity,fun X => ?_⟩
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [norm_mul,oscillation_norm,mul_one]
  exact (m x (uIoc_subset_uIcc hx)).trans (le_abs_self _)

theorem once (hf : ContDiff ℝ ∞ f) (s t c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, ‖test s t c X f * X‖ ≤ C := by
  obtain ⟨C,hC,b⟩ := bounded (D_smooth hf c) s t c
  refine ⟨‖edge c f t‖ + ‖edge c f s‖ + C,by positivity,fun X => ?_⟩
  rw [recursion hf,ends]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans ?_) (b _)
  simp only [norm_mul,oscillation_norm,mul_one,le_refl]

#print axioms recursion
#print axioms once

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
