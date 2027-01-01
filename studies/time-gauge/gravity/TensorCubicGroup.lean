import TensorCubicFlow

/-! # All strong derivatives of the switched vacuum and the one-triangle experiment -/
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

open Wick
open scoped ComplexConjugate

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

def preparation (a : ℝ) : fixed e := h.flow e u a (Torus.state e c u)

theorem derivatives (n : ℕ) :
    iteratedDeriv n (h.preparation e u) =
      fun a => Complex.I^n • (h.flow e u a (h.power e u n)) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero,h.power_zero,pow_zero]
    funext a
    rw [one_smul]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext a
    rw [pow_succ,mul_smul]
    exact ((h.flow_initial e u a (h.power_in e u n)).const_smul (Complex.I^n)).deriv

theorem smooth : ContDiff ℝ ∞ (h.preparation e u) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [h.derivatives e u n]
  exact fun a => ((h.flow_initial e u a (h.power_in e u n)).const_smul (Complex.I^n)).differentiableAt

theorem at_origin (n : ℕ) :
    iteratedDeriv n (h.preparation e u) 0 = Complex.I^n • h.power e u n := by
  simp only [h.derivatives,h.flow_zero]

theorem trials : Readout.Trials e s t c f (h.preparation e t) :=
  Readout.from_derivative e h.toBump h.ne
    (fun α => ((h.flow e t α).norm_map _).trans (Torus.unit _ _ _))
    (h.flow_zero _ _ _) (h.flow_derivative e t)

open Readout.Scale in
theorem calibrated_group {g : Triad} (P : Protocol g) (hc : c ≠ 0)
    (H : History s t (P.applied e c)) :
    P.report e ((P.physical e hc H).preparation e t) = (c,t) :=
  P.reads e hc H ((P.physical e hc H).trials e)

#print axioms derivatives
#print axioms smooth
#print axioms at_origin
#print axioms trials
#print axioms calibrated_group

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
