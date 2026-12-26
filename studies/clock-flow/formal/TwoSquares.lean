import ClockFlow.CanonicalLaw

/-! A local identity expressing the excess energy by two squares
and an exact derivative. Its two boundary terms pay for the atoms. -/
noncomputable section
namespace ClockFlow.Interval
open Real
variable {s a b c R : ℝ}

def fluxRate (s c R V u g J j : ℝ) :=
  2*(j*u+J*g)+((2*J*j*R+J^2*V)*V+J^2*R*(s^2*R))/c

theorem squares (s V u g J : ℝ) (hc : 0 < c) (p : 0 < R) :
    let r := c/R^2
    r*(g^2-s^2*u^2) + s^2*fluxRate s c R V u g J (r*u) =
      r*(g+s^2*J/r)^2 + s^2/c*(r*u*R+J*V)^2 := by
  dsimp only [fluxRate]
  field_simp
  ring

namespace Model
variable (p : Model s a b) (f g : Field)

def correction (x : ℝ) :=
  2*(p.flux f x*f x)+(p.flux f x)^2*shape s a x*velocity s a x/densityFactor s a

def changeRate (x : ℝ) := fluxRate s (densityFactor s a) (shape s a x) (velocity s a x)
  (f x) (g x) (p.flux f x) (p.rateField f x)

theorem pointwise (x : ℝ) :
    0 ≤ density s a x * ((g x)^2-s^2*(f x)^2) + s^2*p.changeRate f g x := by
  rw [show p.changeRate f g x = fluxRate s (densityFactor s a) (shape s a x)
    (velocity s a x) (f x) (g x) (p.flux f x) (density s a x*f x) by rfl,density,
    squares _ _ _ _ _ p.factor_pos (p.positive x)]
  exact add_nonneg (mul_nonneg (p.density_pos x).le (sq_nonneg _))
    (mul_nonneg (div_nonneg (sq_nonneg _) p.factor_pos.le) (sq_nonneg _))

theorem derivative_correction (h : Jet f g) (x : ℝ) :
    HasDerivAt (p.correction f) (p.changeRate f g x) x := by
  have j := p.flux_jet f x
  have r := first_jet s a x
  have v := second_jet s a x
  convert ((j.fun_mul (h x)).const_mul 2).add
    ((((j.fun_pow 2).fun_mul r).fun_mul v).div_const (densityFactor s a)) using 1
  simp [changeRate,fluxRate]

theorem rate_cont : Continuous (p.changeRate f g) := by
  unfold changeRate fluxRate
  fun_prop

theorem correction_left : p.correction f 0 = a*(f 0)^2 := by
  rw [correction,p.flux_left]
  have e := p.factor_pos
  field_simp
  linear_combination (a*(f 0)^2)*left_rule s a

theorem correction_right (h : p.law.mean f = 0) : p.correction f 1 = -b*(f 1)^2 := by
  rw [correction,p.flux_right h]
  have e := p.factor_pos
  field_simp
  linear_combination (b*(f 1)^2)*p.right_rule

end Model
end ClockFlow.Interval
