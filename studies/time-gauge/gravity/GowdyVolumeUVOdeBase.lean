import GowdyVolumeUVOdeSeries
import GowdyVolumeUVOdeSystem

/-! # The global normalized column

Removing the rotating phase gives an exact solution at every real
frequency, including zero. The series also bounds both coordinates
without a frequency-dependent constant.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Series

def first (w a : ℝ) := value true w a
def second (w a t : ℝ) := phase (-(w * Real.exp t)) * value false w a t

theorem first_init (w a : ℝ) : first w a a = 1 := initial true w a

theorem second_init (w a : ℝ) : second w a a = 0 := by
  rw [second,initial,show start false = 0 from rfl,mul_zero]

theorem phase_deriv (w b : ℝ) :
    HasDerivAt (fun t => phase (-(w * Real.exp t)))
      (-I * (w:ℂ) * (Real.exp b:ℂ) * phase (-(w * Real.exp b))) b := by
  have hd := ((((Real.hasDerivAt_exp b).const_mul w).neg).ofReal_comp.mul_const I).cexp
  refine hd.congr_deriv ?_
  change phase (-(w * Real.exp b)) * _ = _
  push_cast
  ring

theorem evolves (w a : ℝ) : Evolves w (first w a) (second w a) := by
  constructor
  · intro b
    refine (derivative true w a b).congr_deriv ?_
    simp only [Bool.not_true,link,if_true,second]
    ring
  · intro b
    refine ((phase_deriv w b).mul (derivative false w a b)).congr_deriv ?_
    have he : phase (-(w * Real.exp b)) * phase (w * Real.exp b) = 1 := by
      rw [← Weyl.phase_add,neg_add_cancel,Weyl.phase_zero]
    simp only [Bool.not_false,link,Bool.false_eq_true,if_false,first,second]
    linear_combination (value true w a b / 2) * he

theorem det (w a b : ℝ) : ‖first w a b‖^2 - ‖second w a b‖^2 = 1 := by
  rw [(evolves w a).det a b,first_init,second_init,norm_one,norm_zero]
  norm_num

#print axioms first
#print axioms second
#print axioms first_init
#print axioms second_init
#print axioms phase_deriv
#print axioms evolves
#print axioms det
end Series

def solve (w a : ℝ) : Pair w a where
  u := Series.first w a
  v := Series.second w a
  u_init := Series.first_init w a
  v_init := Series.second_init w a
  du := (Series.evolves w a).du
  dv := (Series.evolves w a).dv
  det := Series.det w a

theorem solve_continuous : Continuous (fun z : ℝ × ℝ × ℝ =>
    ((solve z.1 z.2.1).u z.2.2, (solve z.1 z.2.1).v z.2.2)) := by
  have hc : Continuous (fun z : ℝ × ℝ × ℝ => -(z.1 * Real.exp z.2.2)) := by fun_prop
  exact (Series.joint true).prodMk ((Weyl.phase_cont.comp hc).mul (Series.joint false))

theorem solve_bound (w a b : ℝ) :
    ‖(solve w a).u b‖ ≤ Real.exp (|b-a|/2) ∧
    ‖(solve w a).v b‖ ≤ Real.exp (|b-a|/2) := by
  refine ⟨Series.bound true w a b,?_⟩
  change ‖Series.second w a b‖ ≤ _
  rw [Series.second,norm_mul,Weyl.phase_norm,one_mul]
  exact Series.bound false w a b

#print axioms solve
#print axioms solve_continuous
#print axioms solve_bound
end ADM.Gowdy.VolumeUV
