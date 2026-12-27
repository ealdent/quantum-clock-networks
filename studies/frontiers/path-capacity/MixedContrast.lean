import Frontiers.path_capacity.extensions.SelectionClassification

/-! Exact distinguishability geometry for a mixed two-level unitary orbit. The length uses its off-diagonal amplitude, which need not saturate positivity. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

def frequency (C : Clock 2) := |(C.energy 0-C.energy 1)/2|

def radius (R : Orbit C) := 2 * ‖R.init 0 1‖

variable (R : Orbit C)

theorem tr : R.init.trace = 1 := by
  simp only [trace,diag_apply,R.diag,← Complex.ofReal_sum,C.total,Complex.ofReal_one]

theorem phase_pair (C : Clock 2) (s : ℝ) :
    wave ((C.energy 0-C.energy 1)*s) * wave ((C.energy 1-C.energy 0)*s) = 1 := by
  rw [← wave_add,show (C.energy 0-C.energy 1)*s+(C.energy 1-C.energy 0)*s = 0 by ring]
  simp [wave]

theorem determinant (s : ℝ) : (evolve C s R.init).det = R.init.det := by
  rw [det_fin_two,det_fin_two]
  simp only [evolve_cell,sub_self,zero_mul,show wave 0 = 1 by simp [wave],mul_one]
  rw [mul_mul_mul_comm,phase_pair,mul_one]

theorem contrast (s : ℝ) :
    (R.init*R.init).trace.re - (R.init * evolve C s R.init).trace.re =
    (radius R * sin (frequency C * s))^2 := by
  let g := (C.energy 0-C.energy 1)*s
  have m : R.init 0 1 * R.init 1 0 = (‖R.init 0 1‖:ℂ)^2 := by
    rw [← R.ps.1.apply 1 0,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  have z : (R.init*R.init).trace - (R.init * evolve C s R.init).trace =
      (R.init 0 1 * R.init 1 0) * (2 - (wave g + wave (-g))) := by
    simp only [trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,evolve_cell,sub_self,
      zero_mul,show wave 0 = 1 by simp [wave],mul_one,
      show (C.energy 1-C.energy 0)*s = -g by unfold g;ring]
    unfold g
    ring
  have w : (sin (frequency C * s))^2 = sin (g/2)^2 := by
    unfold g frequency
    rw [← div_mul_eq_mul_div]
    rcases le_total 0 ((C.energy 0-C.energy 1)/2) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,sin_neg,neg_sq]
  rw [← Complex.sub_re,z,m,← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.sub_re,
    Complex.add_re,wave_re,wave_re,cos_neg,Complex.re_ofNat,radius,mul_pow,w]
  have t := Real.cos_two_mul (g/2)
  rw [show 2*(g/2) = g by ring] at t
  rw [t,Real.sin_sq]
  ring

end
end MixedDate
