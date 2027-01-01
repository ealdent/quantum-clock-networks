import ClockFlow.ForcedDensity

/-! Build the claimed distribution, including the two atoms.
Its cumulative law at every interior grid agrees with the finite one. -/
noncomputable section
namespace ClockFlow.Interval
open Real MeasureTheory

structure Model (s a b : ℝ) : Prop where
  rate : 0 < s
  left : 0 < a
  right : 0 < b
  sat : shortfall s a b = 0

variable {s a b : ℝ}

def cumulative (s a x : ℝ) := a*cosh (s*x)/shape s a x
def velocity (s a : ℝ) := s • mode s (optimalCenter s a)

theorem first_jet (s a : ℝ) : Jet (shape s a) (velocity s a) := partner_jet _ _
theorem second_jet (s a : ℝ) : Jet (velocity s a) ((s^2) • shape s a) := by
  intro x
  convert (mode_jet s (optimalCenter s a) x).const_mul s using 1
  simp [shape,sq,mul_assoc]

namespace Model
variable (p : Model s a b)
include p

theorem right_eq : b = (1-a)/(1+a*sinh s^2) := by
  have a0 := p.left
  have h := p.sat
  unfold shortfall at h
  rw [cosh_sq] at h
  rw [eq_div_iff (by positivity)]
  linarith

theorem left_lt : a < 1 := by
  have r := p.right
  rw [p.right_eq] at r
  have a0 := p.left
  exact sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp r)

theorem positive (x : ℝ) : 0 < shape s a x := shape_pos p.left p.left_lt.le s x

theorem factor_pos : 0 < densityFactor s a :=
  div_pos (mul_pos (mul_pos (mul_pos p.left (sub_pos.mpr p.left_lt)) p.rate)
    (sinh_pos_iff.mpr p.rate)) (cosh_pos _)

theorem density_pos (x : ℝ) : 0 < density s a x :=
  div_pos p.factor_pos (sq_pos_of_pos (p.positive x))

theorem density_cont : Continuous (density s a) :=
  continuous_const.div ((shape s a).continuous.pow 2) (fun x => (sq_pos_of_pos (p.positive x)).ne')

theorem derivative (x : ℝ) : HasDerivAt (cumulative s a) (density s a x) x := by
  have w : sinh (s*x)*shape s a x-cosh (s*x)*mode s (optimalCenter s a) x =
      -optimalCenter s a := by
    simp [shape,partner,mode,ch,sh]
    linear_combination -(optimalCenter s a)*cosh_sq (s*x)
  convert (((shift_deriv s x).cosh.const_mul a).div (first_jet s a x) (p.positive x).ne') using 1
  rw [density]
  congr 1
  change densityFactor s a = a*(sinh (s*x)*s)*shape s a x -
    a*cosh (s*x)*(s*mode s (optimalCenter s a) x)
  calc
    _ = a*s*(-optimalCenter s a) := by rw [densityFactor,optimalCenter]; ring
    _ = _ := by rw [← w]; ring

theorem curve (x : ℝ) :
    cumulative s a x = Distance.cumulative (cosh s) (cosh (s*x)) (cosh (s*(1-x))) a := by
  have c := cosh_pos s
  rw [cumulative,shape_eq,Distance.cumulative,Distance.both]
  have z := p.positive x
  rw [shape_eq] at z
  rw [div_eq_div_iff z.ne' (by
    have e := sub_pos.mpr p.left_lt
    have a0 := p.left
    positivity)]
  field_simp

theorem at_one : cumulative s a 1 = 1-b := by
  have c := cosh_pos s
  have s0 : 0 < 1+a*sinh s^2 := by have a0 := p.left; positivity
  rw [p.curve]
  simp only [Distance.cumulative,Distance.both,mul_one,sub_self,mul_zero,cosh_zero,one_mul]
  rw [show cosh s*cosh s*a+(1-a) = 1+a*sinh s^2 by rw [← sq,cosh_sq]; ring,p.right_eq]
  field_simp
  rw [cosh_sq]
  ring

theorem interior_mass : (∫ x in (0:ℝ)..1, density s a x) = 1-a-b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.derivative x)
    (p.density_cont.intervalIntegrable 0 1),p.at_one]
  simp [cumulative,shape,partner,sh,ch]
  ring

end Model
end ClockFlow.Interval
