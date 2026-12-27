import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Equal sources and equal corner values force the affine shift of
   the interior dilaton. Functions are smooth extensions to the line.
   The boundary and canonical identifications are separate inputs. -/
noncomputable section
namespace JTInterior

theorem zero_derivative {f : ℝ → ℝ} (h : ∀ z, HasDerivAt f 0 z) (x y : ℝ) :
    f x = f y :=
  is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) x y

theorem homogeneous (f p : ℝ → ℝ) (df : ∀ z, HasDerivAt f (p z) z)
    (dp : ∀ z, HasDerivAt p 0 z) (endpt : f 1 = 0) (q : ℝ) :
    f q = (1-q)*f 0 := by
  have h : ∀ z, HasDerivAt (fun y => f y - p 0 * y) 0 z := by
    intro z
    have hz := (df z).sub ((hasDerivAt_id' z).const_mul (p 0))
    rw [zero_derivative dp z 0, mul_one, sub_self] at hz
    exact hz
  have a := zero_derivative h q 0
  have b := zero_derivative h 1 0
  rw [endpt] at b
  have slope : p 0 = - f 0 := by linarith
  rw [slope] at a
  linarith

theorem profile (P Q D E T : ℝ → ℝ) (k : ℝ)
    (hp : ∀ z, HasDerivAt P (D z) z) (hq : ∀ z, HasDerivAt Q (E z) z)
    (hd : ∀ z, HasDerivAt D (-T z) z) (he : ∀ z, HasDerivAt E (-T z) z)
    (corner : Q 1 = P 1) (tip : 2*(P 0-Q 0) = k) (q : ℝ) :
    Q q = P q - (1-q)*k/2 := by
  have h : ∀ z, HasDerivAt (fun x => E x - D x) 0 z := by
    intro z
    have s := (he z).sub (hd z)
    rw [sub_self] at s
    exact s
  have r := homogeneous (fun x => Q x - P x) (fun x => E x - D x)
    (fun z => (hq z).sub (hp z)) h (sub_eq_zero.mpr corner) q
  rw [← tip]
  linarith

def probe (P : ℝ → ℝ) : ℝ := 4*(P (3/4) - P (1/4))

theorem transfer (P Q : ℝ → ℝ) (k : ℝ)
    (h : ∀ q, Q q = P q - (1-q)*k/2) :
    probe Q = probe P + k := by
  unfold probe
  rw [h,h]
  ring

def green (q x : ℝ) := min q x - q*x

theorem left_weight (x : ℝ) (hx : x ≤ 1/4) :
    4*(green (3/4) x - green (1/4) x) = -2*x := by
  unfold green
  rw [min_eq_right (by linarith : x ≤ 3/4), min_eq_right hx]
  ring

/-- In a single-quantum sector the weighted source term is independent
    of both bits even if levels are populated with unequal weights. -/
theorem four_modes (p q r s ν : ℝ) (mass : p+q+r+s=1) :
    ν*p+ν*q+ν*r+ν*s=ν := by
  rw [← mul_add, ← mul_add, ← mul_add, mass, mul_one]

#print axioms zero_derivative
#print axioms homogeneous
#print axioms profile
#print axioms transfer
#print axioms left_weight
#print axioms four_modes
end JTInterior
