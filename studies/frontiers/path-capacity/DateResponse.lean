import Frontiers.path_capacity.extensions.DateAxis

/-! The matching phase test reads equal-prior endpoint signals in a single use. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

namespace Axis
variable (x : ℝ)

theorem response (p : ℝ) :
    (spin x * ((p:ℂ) - p * wave (-2*x))).re /2 = p*sin x := by
  have t : spin x * ((p:ℂ) - p * wave (-2*x)) =
      (p:ℂ)*Complex.I*(wave x - wave (-x)) := by
    have w : wave x * wave (-2*x) = wave (-x) := by
      rw [← wave_add,show x+-2*x = -x by ring]
    rw [spin,← w]
    ring
  have i (y) : (wave y).im = -sin y := (Complex.exp_ofReal_mul_I_im _).trans (sin_neg _)
  rw [t]
  simp [Complex.mul_re,Complex.mul_im,i]
  ring

def answer (C : Clock 2) :=
  score ((Orbit.pure C).avg (Measure.dirac start)) ((Orbit.pure C).avg (Measure.dirac finish))
    (yes x) (no x)

theorem endpoint (C : Clock 2) (h : C.energy 1-C.energy 0 = 2*x) :
    answer x C = 1/2 + (√(C.p 0)*√(C.p 1))*sin x := by
  rw [answer,Orbit.point,Orbit.point,Orbit.pure_state,Orbit.pure_state,
    read_score x (C.source.tr _) (C.source.tr _) (C.source.ps _).1 (C.source.ps _).1,
    C.cell,C.cell]
  have t : C.energy 0 - C.energy 1 = -2*x := by linarith
  simp only [t,start,finish,mul_zero,mul_one,show wave 0 = 1 by simp [wave]]
  rw [← Complex.ofReal_mul,response]
end Axis

end
end DateBit
