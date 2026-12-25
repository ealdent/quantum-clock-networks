import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace Transfer
open Real
/-- The local subtraction is the average of the two edge rows and
    columns, minus the corner average. These are the four subrectangles
    at the entry x. -/
def center (l r b t ll lr rl rr : ℝ) :=
  (l+r+b+t)/2 - (ll+lr+rl+rr)/4

theorem centered (x l r b t ll lr rl rr : ℝ)
    (a : 0 ≤ x-l-b+ll) (c : 0 ≤ r-x-rl+b)
    (d : 0 ≤ t-lr-x+l) (e : 0 ≤ rr-r-t+x) :
    |x - center l r b t ll lr rl rr| ≤ (rr-rl-lr+ll)/4 := by
  unfold center
  rw [abs_le]
  constructor <;> linarith

/-- Conversely no diagonal local functions u,v can remove more
    than this from the four extreme channels. -/
theorem optimal (ll lr rl rr u v w z M : ℝ)
    (a : |ll-u-w| ≤ M) (b : |lr-u-z| ≤ M)
    (c : |rl-v-w| ≤ M) (d : |rr-v-z| ≤ M) :
    (rr-rl-lr+ll)/4 ≤ M := by
  linarith [(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp c).1,(abs_le.mp d).2]

/-- Four corners in the additive case. For convex f with f(0)=0
    and increasing derivative, balancing both spans is optimal. -/
theorem balance (lo x y z u v w mid : ℝ)
    (a : lo-w ≤ x-v) (b : w ≤ y-u) (midpoint : 2*mid ≤ u+v) :
    z-x-y+lo ≤ z-2*mid := by linarith

/-- Convexity after changing the variable to squared rest action.
    s and t here are j²,k² with 0≤j≤k≤Δ/2. -/
def kernel (D B s v : ℝ) := D^2-4*s+4*B*s*v+s^2*v^2

theorem kernelOrder (D B s t v : ℝ) (st : s ≤ t)
    (sign : (s+t)*v^2 + 4*B*v ≤ 4) :
    kernel D B t v ≤ kernel D B s v := by
  unfold kernel
  linarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr sign)]

theorem exterior (D B s t v : ℝ) (sto : s+t ≤ D^2/2)
    (hD : 0 ≤ D*v) (d : D*v ≤ 1) (hB : B*v + D*v/2 ≤ 1) :
    (s+t)*v^2 + 4*B*v ≤ 4 := by
  nlinarith [mul_le_mul_of_nonneg_right sto (sq_nonneg v),
    mul_nonneg hD (sub_nonneg.mpr d)]

section Algebra
variable {R : Type*} [Ring R]

theorem eraseLocal (u v p : R) (h : v*u=1) (k : u*p=p*u) :
    v*p*u=p := by rw [mul_assoc,← k,← mul_assoc,h,one_mul]

/-- Two-level gate after removing both local phases. -/
theorem mixedSign (a b : R) :
    (1+1)*(1+1)*(a*b) =
    ((1+1)*a-1)*((1+1)*b-1) + (1+1)*a + (1+1)*b - 1 := by
  noncomm_ring
end Algebra

/-- On the correlated source a single fixed transverse quadrature
    in a known frame realizes the half-chord. -/
theorem chord (x y : ℝ) :
    cos (x-((x+y)/2+π/2))-cos (y-((x+y)/2+π/2)) = 2*sin ((x-y)/2) := by
  rw [show x-((x+y)/2+π/2)=(x-y)/2-π/2 by ring,
      show y-((x+y)/2+π/2)= -((x-y)/2)-π/2 by ring,
      cos_sub_pi_div_two,cos_sub_pi_div_two,sin_neg]
  ring

theorem contraction (p q x b : ℝ) (bp : 0 ≤ b)
    (hx : |p-q| ≤ 2*b*|sin (x/2)|) :
    1/2+|p-q|/2 ≤ 1/2+b*|x|/2 := by
  have h := abs_sin_le_abs (x:=x/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith [mul_le_mul_of_nonneg_left h bp]

#print axioms centered
#print axioms optimal
#print axioms balance
#print axioms kernelOrder
#print axioms exterior
#print axioms eraseLocal
#print axioms mixedSign
#print axioms chord
#print axioms contraction
end Transfer
