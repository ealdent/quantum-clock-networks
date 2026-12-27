import Std
/-!
Scalar and list certificates for the coherent-copy comparison in E6-E7.
Use weights, summed moments and ratios as inputs. The identification of
the compressed quadratic form and finite quantum spectral facts are written.
-/
open Lean.Grind Std
namespace Histogram
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

theorem sq (x : F) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact OrderedRing.mul_nonneg p p
  · have q : 0 ≤ -x := by grind
    have u := OrderedRing.mul_nonneg q q
    grind

theorem affinity {a b z : F} (sum : 0 < a+b) (pos : 0 ≤ z)
    (prod : z*z=a*b) : 2*a*b/(a+b) ≤ z := by
  have d : 0 ≤ a+b-2*z := by
    by_cases p : a+b < 2*z
    · have q := OrderedRing.mul_pos (show 0 < 2*z-(a+b) by grind)
        (show 0 < 2*z+(a+b) by grind)
      have n := sq (a-b)
      grind
    · grind
  have e := OrderedRing.mul_nonneg d pos
  have inv : (a+b) * (2*a*b/(a+b)) = 2*a*b := by
    have nz : a+b ≠ 0 := by grind
    grind
  by_cases p : z < 2*a*b/(a+b)
  · have t := OrderedRing.mul_pos sum (show 0 < 2*a*b/(a+b)-z by grind)
    grind
  · grind

/-- Each summand in the Cauchy certificate for E[X/D] has the form
    p*X/D * (c-D)^2 for a fixed coefficient c. -/
theorem term {z d x : F} (ratio : z*d=x) (pos : 0 ≤ z) (c : F) :
    0 ≤ z*c*c - 2*c*x + x*d := by
  have k := OrderedRing.mul_nonneg pos (sq (c-d))
  rw [← ratio]
  grind

def total {A : Type} (L : List A) (f : A → F) := (L.map f).sum

theorem sum_terms {A : Type} (L : List A) (z d x : A → F)
    (ratio : ∀ a, z a * d a = x a) (pos : ∀ a, 0 ≤ z a) (c : F) :
    0 ≤ total L z*c*c - 2*c*total L x + total L (fun a => x a*d a) := by
  induction L with
  | nil => simp [total]; grind
  | cons a l ih =>
    have k := term (ratio a) (pos a) c
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

/-- C is the product of the row-sum bounds. Use c=C to avoid divisions. -/
theorem minorize {A : Type} (L : List A) (z d x : A → F)
    (ratio : ∀ a, z a * d a = x a) (pos : ∀ a, 0 ≤ z a)
    (C : F) (hp : 0 < C)
    (upper : total L (fun a => x a*d a) ≤ C * total L x)
    (floor : F) (lo : C*floor ≤ total L x) :
    floor ≤ total L z := by
  have h := sum_terms L z d x ratio pos C
  by_cases p : total L z < floor
  · have t := OrderedRing.mul_pos hp (show 0 < floor-total L z by grind)
    have u := OrderedRing.mul_pos hp t
    have w := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0 ≤ C by grind)
    grind
  · grind

theorem pin_gap {x y t : F} (_x0 : 0 ≤ x) (_y0 : 0 ≤ y)
    (h : t ≤ 2*x*y) : t ≤ x*x+y*y := by
  have v := sq (x-y)
  grind

/-- A Rayleigh quotient r for the sum of two projections satisfies
    r^2 ≤ r + 2c xy where x^2 + y^2 = r. -/
theorem projection_bound {x y r c : F} (_x0 : 0 ≤ x) (_y0 : 0 ≤ y)
    (nn : 0 ≤ c) (norm : x*x+y*y=r) (angle : r*r ≤ r + c*(2*x*y)) :
    r ≤ 1+c := by
  have t := pin_gap (t:=2*x*y) _x0 _y0 (by grind)
  have u := OrderedRing.mul_le_mul_of_nonneg_left t nn
  rw [norm] at u
  by_cases p : 1+c < r
  · have w := OrderedRing.mul_pos (show 0 < r by grind) (show 0 < r-1-c by grind)
    grind
  · grind

#print axioms sq
#print axioms affinity
#print axioms term
#print axioms sum_terms
#print axioms minorize
#print axioms pin_gap
#print axioms projection_bound
end Histogram
