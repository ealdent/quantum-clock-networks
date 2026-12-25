import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace JTSpacing

def kin (B d r j : ℝ) := d^2*r^4/(4*j^2) - r^4 + B*r^2 + j^2/4
def slope (d r j : ℝ) := d^2*r^4/(2*j^3) - j/2

/-- -∂ⱼ D at j = r(l-w), with l,w evaluated at rest. -/
theorem restSlope (r l w : ℝ) (hr : 0 < r) (hl : w < l) :
    slope (l^2-w^2) r (r*(l-w)) = 2*r^2*l*w/(r*(l-w)) := by
  have pos := sub_pos.mpr hl
  unfold slope
  field_simp
  ring

/-- D is convex in j. This identity remains valid at the limiting stop. -/
theorem lower (B d r j k : ℝ) (hj : 0 < j) (hk : 0 < k) :
    kin B d r k + slope d r k*(k-j) ≤ kin B d r j := by
  have h : kin B d r j - (kin B d r k + slope d r k*(k-j)) =
      (j-k)^2*(1/4+d^2*r^4*(k+2*j)/(4*j^2*k^3)) := by
    unfold kin slope
    field_simp
    ring
  rw [← sub_nonneg,h]
  positivity

theorem limit (B d r j k : ℝ) (hj : 0 < j) (hk : 0 < k)
    (stop : kin B d r k = 0) :
    slope d r k*(k-j) ≤ kin B d r j := by
  simpa [stop] using lower B d r j k hj hk

theorem aboveCritical (r l w m b : ℝ) (hr : 0 < r) (hl : w < l) (hw : 0 < w)
    (a : l^2 = r^2-m) (c : w^2 = r^2-b) (mass : 0 ≤ m+b) :
    (b-m)/2 ≤ r*(l-w) := by
  have p : l+w ≤ 2*r := by nlinarith [sq_nonneg (l-w)]
  linarith [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr hl.le)]

/-- DEC maps to nonnegative radial derivative of j. -/
theorem dec (rho p r dj : ℝ) (hr : 0 < r) (cap : p ≤ rho)
    (law : dj=r*(rho-p)) : 0 ≤ dj :=
  law.symm ▸ mul_nonneg hr.le (sub_nonneg.mpr cap)

/-- At the largest radius R the maximum allowed j has D(R)=0.
    At smaller radii keep that action frozen to get a sharp envelope. -/
theorem turnEnvelope (B d r R k : ℝ) (hk : 0 < k) (hR : 0 < R)
    (turn : kin B d R k = 0) :
    kin B d r k = B*r^2*(1-r^2/R^2)+k^2/4*(1-r^4/R^4) := by
  have h : kin B d r k - (B*r^2*(1-r^2/R^2)+k^2/4*(1-r^4/R^4)) =
      kin B d R k * (r^4/R^4) := by
    unfold kin
    field_simp
    ring
  rw [turn,zero_mul] at h
  exact sub_eq_zero.mp h

/-- A sharp free-shell example when j = Δ/2. -/
theorem critical (B d r : ℝ) (hd : 0 < d) :
    kin B d r (d/2) = B*r^2+d^2/16 := by
  unfold kin
  field_simp
  ring

/-- Upper bound on the adjacent interval in action for the free shell. -/
theorem nearby (B d r j e : ℝ) (hd : 0 < d) (hj : d/4 ≤ j) (h : j ≤ d/2)
    (gap : d/2-j ≤ e) :
    kin B d r j ≤ B*r^2 + d^2/16 + (16*e/d)*r^4 := by
  have jp : 0 < j := by linarith
  have ep : 0 ≤ e := by linarith
  have a : d^2/(4*j^2) - 1 ≤ 16*e/d := by
    field_simp
    have g1 := mul_le_mul gap (show d/2+j ≤ d by linarith) (by positivity) ep
    have g2 := mul_le_mul_of_nonneg_right
      (show (d/4)^2 ≤ j^2 by nlinarith) (show 0 ≤ e by linarith)
    linarith [mul_le_mul_of_nonneg_right g1 hd.le]
  have b := mul_le_mul_of_nonneg_right a (show 0 ≤ r^4 by positivity)
  have c : d^2*r^4/(4*j^2) = d^2/(4*j^2)*r^4 := by ring
  unfold kin
  rw [c]
  nlinarith

#print axioms restSlope
#print axioms lower
#print axioms limit
#print axioms aboveCritical
#print axioms dec
#print axioms turnEnvelope
#print axioms critical
#print axioms nearby
end JTSpacing
