import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Sampling

/-- If neither contribution can reach the full correlation alone or
    in combination, the maximum occurs at both upper endpoints. -/
theorem monotone (a d A D b c : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hD : 0 ≤ D) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u : a^2+d^2=1) (v : A^2+D^2=1)
    (le : a ≤ A) (room : b ≤ D) (other : A ≤ c) :
    a*c+b*d ≤ A*c+b*D := by
  have hA := ha.trans le
  have h : D ≤ d := by nlinarith [mul_nonneg (sub_nonneg.mpr le) (add_nonneg hA ha)]
  rcases le.eq_or_lt with haA | haA
  · subst A
    have z : D = d := by nlinarith
    rw [z]
  have scale : b*(A+a) ≤ c*(d+D) := by
    nlinarith only [mul_le_mul_of_nonneg_right (show a ≤ c from le.trans other) hb,
      mul_le_mul_of_nonneg_right other hb, mul_le_mul_of_nonneg_left (room.trans h) hc,
      mul_le_mul_of_nonneg_left room hc]
  apply le_of_mul_le_mul_right _ (show 0 < d+D by
    have : 0 < d := by nlinarith [mul_pos (sub_pos.mpr haA) (show 0 < A+a by linarith)]
    linarith)
  have eq : b*(A+a)*(A-a) = b*(d-D)*(d+D) := by
    have e : (A+a)*(A-a) = (d-D)*(d+D) := by nlinarith
    rw [mul_assoc, e, mul_assoc]
  nlinarith only [eq, mul_le_mul_of_nonneg_right scale (sub_nonneg.mpr le)]

theorem envelope (a d b c A D B C : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (u : a^2+d^2=1) (v : A^2+D^2=1) (w : b^2+c^2=1) (x : B^2+C^2=1)
    (le : a ≤ A) (le' : b ≤ B) (room : A^2+B^2 ≤ 1) :
    a*c+b*d ≤ A*C+B*D := by
  have left : B ≤ D := by nlinarith
  have right : A ≤ C := by nlinarith
  have k : C ≤ c := by nlinarith [mul_nonneg (sub_nonneg.mpr le') (show 0 ≤ b+B by linarith)]
  have h := monotone a d A D b c ha hd hD hb hc u v le (le'.trans left) (right.trans k)
  have g := monotone b c B C A D hb hc hC (ha.trans le) hD w x le' right left
  linarith

theorem cap (a d b c : ℝ) (u : a^2+d^2=1) (v : b^2+c^2=1) : a*c+b*d ≤ 1 := by
  nlinarith [sq_nonneg (a-c), sq_nonneg (b-d)]

/-- m is the common untouched record rate. z is the sampling probability.
    h bounds each of the two unnormalized covariance terms. -/
theorem contrast (z m q r j k e h : ℝ) (hz : 0 < z)
    (credit : z*q-j ≤ z*e) (debit : k-z*r ≤ z*e)
    (hi : j-z*m ≤ h) (lo : z*m-k ≤ h) :
    q-r ≤ 2*e + 2*h/z := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hz]
  nlinarith

/-- Odd vectors on the four sign pairs. t is the correlation. -/
theorem plane (a d b c : ℝ) (u : a^2+d^2=1) (v : b^2+c^2=1) :
    (a*c+b*d)^2+(d*c-a*b)^2=1 := by
  calc
    _ = (a^2+d^2)*(b^2+c^2) := by ring
    _ = 1 := by rw [u,v,one_mul]

theorem rotated (a d b c : ℝ) (u : a^2+d^2=1) :
    a*(a*c+b*d)+d*(d*c-a*b)=c := by
  nlinarith only [congrArg (fun z => z*c) u]

#print axioms monotone
#print axioms envelope
#print axioms cap
#print axioms contrast
#print axioms plane
#print axioms rotated
end Sampling
