import ClockFlow.WorstGrid

/-! In the unweighted representation the current derivative has
a drift R'/R satisfying an exact Riccati relation. -/
noncomputable section
namespace ClockFlow.Interval
open Real
variable {s a b : ℝ}

def drift (s a x : ℝ) := velocity s a x / shape s a x

namespace Model
variable (p : Model s a b)
include p

theorem drift_cont : Continuous (drift s a) :=
  (velocity s a).continuous.div (shape s a).continuous (fun x => (p.positive x).ne')

theorem drift_deriv (x : ℝ) :
    HasDerivAt (drift s a) (s^2-drift s a x^2) x := by
  refine ((second_jet s a x).div (first_jet s a x) (p.positive x).ne').congr_deriv ?_
  simp only [ContinuousMap.smul_apply,smul_eq_mul,drift]
  have h := p.positive x
  field_simp

theorem drift_lower (x : ℝ) : -s ≤ drift s a x := by
  have t : 0 ≤ 1+optimalCenter s a := by
    rw [optimalCenter,← neg_le_iff_add_nonneg',le_div_iff₀ (cosh_pos _)]
    have h : sinh s ≤ cosh s := by
      nlinarith [cosh_sq s,cosh_pos s]
    nlinarith [p.left,sinh_pos_iff.mpr p.rate]
  have d : 0 ≤ s*(1+optimalCenter s a)*(cosh (s*x)+sinh (s*x)) := by
    rw [cosh_add_sinh]
    exact mul_nonneg (mul_nonneg p.rate.le t) (exp_pos _).le
  rw [drift,le_div_iff₀ (p.positive x)]
  simp only [velocity,shape,mode,partner,ch,sh,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.add_apply,ContinuousMap.coe_mk]
  linarith

end Model
end ClockFlow.Interval
