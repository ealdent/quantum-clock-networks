import TensorCubicPacket

/-! # Windowed transition coefficients of the actual Einstein vertex -/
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

theorem Bump.integral (h : Bump s t f) (hc : c ≠ 0) (T : Triple) :
    (∫ r in s..t, Window.raise c f r * product T c r) = contribution s t c f T := by
  let v (j : ℕ) (r : ℝ) := Window.stencil c j f r * oscillation c T.sum r
  have vi (j : ℕ) : IntervalIntegrable (v j) MeasureTheory.volume s t :=
    (((h.stencil hc j).regular.continuous).mul (oscillation_cont c T.sum)).intervalIntegrable _ _
  have a := vi 0
  have b := (vi 1).const_mul (T.sum:ℂ)
  have u := (vi 2).const_mul (T.pairs:ℂ)
  have d := (vi 3).const_mul (T.prod:ℂ)
  simp_rw [smear_eq T hc]
  rw [intervalIntegral.integral_add ((a.add b).add u) d,intervalIntegral.integral_add (a.add b) u,
    intervalIntegral.integral_add a b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

def transition (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) :=
  Complex.I * V g * multiplier c (frequencies g) * contribution s t c f (frequencies g)

theorem integrated_source (h : Bump s t f) (hc : c ≠ 0) (g : Triad) (e : Catalog) :
    (∫ r in s..t, f r * sourceRate g e c r) = transition s t c f g := by
  rw [transition,← h.integral hc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Window.raise]
  rw [sourceRate_eq _ _ hc]
  ring

#print axioms Bump.integral
#print axioms integrated_source

end Window

end ADM.Quantum.HJ.TensorCubic
