import ClockFlow.Hyperbolic

/-! The Friedman–Tillich distance bound for the one-coordinate form.
Equality also fixes the centered test exactly. -/
noncomputable section
namespace ClockFlow.Interval
open Real
variable {s r a b : ℝ}

def shortfall (s a b : ℝ) := (1-a)*(1-b)-a*b*cosh s^2
def tilt (s b r : ℝ) := (1+b*sinh s^2)*r+b*cosh s*sinh s
def optimalCenter (s a : ℝ) := -(1-a)*sinh s/cosh s

theorem complete (s a b r : ℝ) :
    shortfall s a b = (1+b*sinh s^2)*reserve s a b r + tilt s b r^2 := by
  unfold shortfall reserve tilt
  linear_combination b*(1-a)*cosh_sq s

theorem center_unique (p : 0 < b) (e : shortfall s a b = 0) (h : tilt s b r = 0) :
    r = optimalCenter s a := by
  unfold shortfall at e
  unfold tilt at h
  rw [optimalCenter,eq_div_iff (cosh_pos _).ne']
  apply mul_left_cancel₀ (show 1+b*sinh s^2 ≠ 0 by positivity)
  linear_combination cosh s*h + sinh s*e - (1-a)*b*sinh s*cosh_sq s

namespace Reading
variable (L : Reading a b)

theorem distance_price (hs : 0 < s) (p : L.Gap s) :
    a*b*cosh s^2 ≤ (1-a)*(1-b) := by
  apply sub_nonneg.mp
  change 0 ≤ shortfall s a b
  rw [complete s a b (L.center s)]
  have z := L.right
  exact add_nonneg (mul_nonneg (by positivity) (L.valid hs p)) (sq_nonneg _)

theorem equilibrium (hs : 0 < s) (p : L.Gap s) (sat : shortfall s a b = 0) :
    L.center s = optimalCenter s a ∧ reserve s a b (L.center s) = 0 := by
  have h := L.valid hs p
  have b' := L.right
  have m : 0 < 1+b*sinh s^2 := by positivity
  have q := complete s a b (L.center s)
  have e : tilt s b (L.center s)^2 = 0 := by
    linarith [mul_nonneg m.le h,sq_nonneg (tilt s b (L.center s))]
  refine ⟨center_unique b' sat (sq_eq_zero_iff.mp e),?_⟩
  exact (mul_eq_zero.mp (show (1+b*sinh s^2)*reserve s a b (L.center s) = 0 by
    linarith)).resolve_left m.ne'

end Reading
end ClockFlow.Interval
