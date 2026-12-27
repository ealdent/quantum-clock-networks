import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Signature (-,+), AdS radius 1. b and -a are exterior/interior
   mass parameters. j = 4G times conserved sheet coefficient. -/
noncomputable section
namespace RingJT

/-- Fixed-mass boundary term on one side after integration by parts.
    f=r²-c, t=T', b=β, e=η', z=K. -/
theorem boundary (r c f b t e z : ℝ) (hf : f=r^2-c)
    (ht : f*t=b) (hz : z=e+r*t) : r*z=r*e+b+c*t := by
  linear_combination r*hz + ht - t*hf

/-- Legendre cancellation on the two faces. Derivative data are
    at fixed radius, with respect to signed radial speed v. -/
theorem lapse (v l w dl dw x y dx dy : ℝ)
    (hl : dl=v*dx) (hw : dw=v*dy) :
    let F := l-w + v*(y-x)
    let D := dl-dw + (y-x) + v*(dy-dx)
    D=y-x ∧ F-v*D=l-w := by
  dsimp
  rw [hl,hw]
  constructor <;> ring

/-- The dilaton jump condition for curvature agrees with the
    radius derivative of the energy junction on a moving branch. -/
theorem pressure (r l w kl kw j : ℝ) (hr : 0 < r)
    (h : r*(l-w)=j) (d : l-w+r*(kl-kw)=0) : kl-kw = -j/r^2 := by
  field_simp
  linear_combination r*d - h

def radial (a b j r : ℝ) :=
  ((a+b)^2-4*j^2)*r^4 + 2*j^2*(b-a)*r^2 + j^4

/-- Converting the velocity equation to inverse radius.
    u=1/r, z=v²/r². -/
theorem inverseRadius (a b j r v : ℝ) (hr : 0 < r) (hj : 0 < j)
    (h : 4*j^2*r^2*v^2 = radial a b j r) :
    v^2/r^2 = ((a+b)^2/(4*j^2)-1)+(b-a)/2*(1/r)^2+j^2/4*(1/r)^4 := by
  unfold radial at h
  field_simp
  linear_combination 2*h

theorem normals (a b j r v l w : ℝ)
    (hl : l^2 = v^2 + r^2 + a) (hw : w^2 = v^2 + r^2 - b)
    (step : r*(l-w) = j) :
    j*(l+w) = r*(a+b) ∧
    2*j*r*w = (a+b)*r^2-j^2 ∧ 2*j*r*l = (a+b)*r^2+j^2 := by
  have hs : j*(l+w) = r*(a+b) := by
    linear_combination r*hl - r*hw - (l+w)*step
  exact ⟨hs, by linear_combination r*hs - j*step, by linear_combination r*hs + j*step⟩

theorem orbit (a b j r v l w : ℝ)
    (hl : l^2 = v^2 + r^2 + a) (hw : w^2 = v^2 + r^2 - b)
    (step : r*(l-w) = j) :
    4*j^2*r^2*v^2 = radial a b j r := by
  have h := (normals a b j r v l w hl hw step).2.1
  unfold radial
  linear_combination (2*j*r*w + ((a+b)*r^2-j^2))*h - 4*j^2*r^2*hw

/-- Reconstruct the unsquared junction. The sign of the exterior normal
    is checked separately on the scattering component. -/
theorem reconstruct (a b j r v : ℝ) (hj : 0 < j) (hr : 0 < r)
    (h : 4*j^2*r^2*v^2 = radial a b j r) :
    let l := ((a+b)*r^2+j^2)/(2*j*r)
    let w := ((a+b)*r^2-j^2)/(2*j*r)
    l^2 = v^2+r^2+a ∧ w^2 = v^2+r^2-b ∧ r*(l-w) = j := by
  unfold radial at h
  dsimp
  constructor
  · field_simp
    linear_combination -h
  constructor
  · field_simp
    linear_combination -h
  · field_simp
    ring

/-- In variable y=4 A r², D=√(j²-ab), the two zeros are a-b ± 2D. -/
theorem roots (a b j r y D : ℝ) (hd : D^2 = j^2-a*b)
    (hy : j^2*y = ((a+b)^2-4*j^2)*r^2) :
    ((a+b)^2-4*j^2)*radial a b j r =
      j^4 * ((y-(a-b+2*D))*(y-(a-b-2*D))) := by
  unfold radial
  linear_combination 4*j^4*hd -
    (j^2*y+((a+b)^2-4*j^2)*r^2 + 2*j^2*(b-a))*hy

/-- A turning point forces a negative interior mass for a standard
    exterior black-hole parameter b>0 on this scattering branch. -/
theorem noBlackInterior (a b j r : ℝ) (hr : 0 < r)
    (hj : 0 < j) (hA : 0 < (a+b)^2-4*j^2)
    (turn : radial a b j r = 0) : b < a := by
  by_contra! ha
  unfold radial at turn
  have h : 0 < ((a+b)^2-4*j^2)*r^4 := mul_pos hA (pow_pos hr _)
  have k : 0 ≤ 2*j^2*(b-a)*r^2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ha)) (sq_nonneg _)
  linarith [pow_pos hj 4]

/-- Ordinary positive exterior normal throughout the outer component.
    A radial zero at or below the candidate sign change is spurious here. -/
theorem signAtTurn (a b D j y : ℝ)
    (hd : D^2 = j^2-a*b) (hp : 0 < D) (hb : 0 < b) (ha : b < a)
    (hy : a-b+2*D ≤ y) :
    (a+b)^2-4*j^2 < (a+b)*y := by
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ a+b by linarith)
  nlinarith [mul_pos (show 0 < a+b by linarith) hp,
    mul_pos hb (sub_pos.mpr ha)]

/-- Routh variation. For outgoing rapidities, sinh(η₊-η₋) has numerator
    v(l-w). This identity fixes the derivative of the radial generating phase. -/
theorem phaseSlope (r j v slope : ℝ) (hj : 0 < j) (hr : 0 < r) (hv : 0 < v)
    (h : v*(j/r)*slope = -j/r^2) : slope = -1/(r*v) := by
  field_simp at h ⊢
  linarith

#print axioms boundary
#print axioms lapse
#print axioms pressure
#print axioms inverseRadius
#print axioms normals
#print axioms orbit
#print axioms reconstruct
#print axioms roots
#print axioms noBlackInterior
#print axioms signAtTurn
#print axioms phaseSlope
end RingJT
