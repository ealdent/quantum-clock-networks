import Init

/- Scalar identities for an internal two-spin controller.
   The even/odd sectors use coordinates in which X_s X_a has fixed parity.
   h and d are positive, eta nonnegative. -/
namespace Autonomous
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In the even sector the two amplitudes in controller branch 0
are (t+h, d+eta). Branch 1 interchanges them. -/
theorem sector (a h t : R) (sq : t*t = a*a+h*h) :
    -h*(t+h)-a*a = -t*(t+h) ∧ -a*(t+h)+h*a = -t*a := by
  grind

theorem response (a h t : R) (sq : t*t = a*a+h*h) :
    t*((t+h)*(t+h)-a*a) = h*((t+h)*(t+h)+a*a) := by grind

theorem match_ray (a h d u t v : R)
    (energy : a*v = d*t) (bias : a*u = d*h) :
    (t+h)*d = (v+u)*a := by grind

theorem difference (d eta h t u : R)
    (even : t*t=(d+eta)*(d+eta)+h*h)
    (odd : u*u=(d-eta)*(d-eta)+h*h) :
    (t-u)*(t+u) = 4*d*eta := by grind


theorem square_error (d eta h t b : R)
    (even : t*t=(d+eta)*(d+eta)+h*h) (bare : b*b=d*d+h*h) :
    (t-b)*(t+b) = eta*(d+d+eta) := by grind

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem no_exact_match (d eta h t b : R) (hd : 0<d) (he : 0<eta) (hh : 0<h)
    (even : t*t=(d+eta)*(d+eta)+h*h) (bare : b*b=d*d+h*h) :
    h*t ≠ h*b := by
  intro eq
  have err := square_error d eta h t b even bare
  have pos : 0 < d+d+eta := by grind
  have p := OrderedRing.mul_pos he pos
  have q := OrderedRing.mul_pos hh p
  have : h*((t-b)*(t+b))=0 := by grind
  rw [err] at this
  grind

end Autonomous
