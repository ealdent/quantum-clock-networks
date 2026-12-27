import Init

/- Exact two-dimensional field block in the basis (psi, Z psi).
   d is half the excitation energy, h the physical bias,
   and t is the positive square root of d^2+h^2.
   Equalities are written without division. -/
namespace FieldResponse
open Lean.Grind
variable {R : Type} [CommRing R]

theorem field_block (d h t : R) (r : t*t = d*d+h*h) :
    -h*h = (d-t)*(d+t) ∧ -h*(d+t) + (d+d)*h = (d-t)*h := by
  grind

theorem block_shift (d h t u v : R) (r : t*t = d*d+h*h) :
    (d+t) * ((t-d)*u*u - 2*h*u*v + (t+d)*v*v) =
    (h*u-(d+t)*v)*(h*u-(d+t)*v) := by
  grind

theorem norm (d h t : R) (r : t*t = d*d+h*h) :
    (d+t)*(d+t)+h*h = 2*t*(d+t) := by
  grind

theorem bias (d h t : R) (r : t*t = d*d+h*h) :
    t * (2*(d+t)*h) = h*((d+t)*(d+t)+h*h) := by
  grind

theorem probabilities (d h t : R) (r : t*t = d*d+h*h) :
    t*(d+t+h)*(d+t+h) = (t+h)*((d+t)*(d+t)+h*h) ∧
    t*(d+t-h)*(d+t-h) = (t-h)*((d+t)*(d+t)+h*h) := by
  grind

/-- If Z labels a nonempty mask, self-adjointness gives a scalar
equality between its energy times the vacuum overlap and zero.
Here the overlap of two different masks reduces to this scalar. -/
theorem overlap_zero [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R]
    (d c : R) (hd : 0 < d) (eig : d*c=0) : c=0 := by
  have : ¬ 0 < c := by
    intro hc
    have := OrderedRing.mul_pos hd hc
    grind
  have : ¬ c < 0 := by
    intro hc
    have := OrderedRing.mul_lt_mul_of_pos_left hc hd
    grind
  grind

end FieldResponse
