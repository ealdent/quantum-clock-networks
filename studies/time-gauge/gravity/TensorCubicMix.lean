import TensorCubicShift

/-! # A single effective source for right triangles of all scales -/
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

def combine (a b d e : ℂ) := a + b + (47/144)*d + (60/1728)*e

def effective (c : ℝ) (f : ℝ → ℂ) (r : ℝ) :=
  combine (stencil c 0 f r) (D c (stencil c 1 f) r)
    (D c (D c (stencil c 2 f)) r) (D c (D c (D c (stencil c 3 f))) r)

theorem cont (h : Bump s t f) (hc : c ≠ 0) : Continuous (effective c f) := by
  have a := (h.stencil hc 0).regular.continuous
  have b := (D_bump (h.stencil hc 1) c).regular.continuous
  have d := (D_bump (D_bump (h.stencil hc 2) c) c).regular.continuous
  have e := (D_bump (D_bump (D_bump (h.stencil hc 3) c) c) c).regular.continuous
  exact ((a.add b).add (continuous_const.mul d)).add (continuous_const.mul e)

theorem fold (h : Bump s t f) (hc : c ≠ 0) {w : ℝ → ℂ} (hw : Continuous w) :
    (∫ r in s..t, effective c f r * w r) = combine
      (∫ r in s..t, stencil c 0 f r * w r)
      (∫ r in s..t, D c (stencil c 1 f) r * w r)
      (∫ r in s..t, D c (D c (stencil c 2 f)) r * w r)
      (∫ r in s..t, D c (D c (D c (stencil c 3 f))) r * w r) := by
  have I {v : ℝ → ℂ} (hv : Bump s t v) :
      IntervalIntegrable (fun r => v r * w r) MeasureTheory.volume s t :=
    (hv.regular.continuous.mul hw).intervalIntegrable _ _
  have a := I (h.stencil hc 0)
  have b := I (D_bump (h.stencil hc 1) c)
  have d := (I (D_bump (D_bump (h.stencil hc 2) c) c)).const_mul (47/144 : ℂ)
  have e := (I (D_bump (D_bump (D_bump (h.stencil hc 3) c) c) c)).const_mul (60/1728 : ℂ)
  simp only [effective,combine,add_mul,mul_assoc]
  rw [intervalIntegral.integral_add ((a.add b).add d) e,
    intervalIntegral.integral_add (a.add b) d,intervalIntegral.integral_add a b,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem spectrum (h : Bump s t f) (hc : c ≠ 0) (x : ℝ) :
    transform s t c (effective c f) x =
      combine (Fourier s t c f (12*x) 0)
        (((12*x:ℝ):ℂ)*Fourier s t c f (12*x) 1)
        (((12*x:ℝ):ℂ)^2*Fourier s t c f (12*x) 2)
        (((12*x:ℝ):ℂ)^3*Fourier s t c f (12*x) 3) := by
  unfold transform test
  rw [fold h hc (oscillation_cont _ _)]
  change combine (test s t c _ _) (test s t c _ _) (test s t c _ _) (test s t c _ _) = _
  rw [D_freq (h.stencil hc 1),D_freq (D_bump (h.stencil hc 2) c),D_freq (h.stencil hc 2),
    D_freq (D_bump (D_bump (h.stencil hc 3) c) c),D_freq (D_bump (h.stencil hc 3) c),
    D_freq (h.stencil hc 3)]
  unfold combine Fourier
  ring

#print axioms fold
#print axioms spectrum

end Scan

end Window

end ADM.Quantum.HJ.TensorCubic
