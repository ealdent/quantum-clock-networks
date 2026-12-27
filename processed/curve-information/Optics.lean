import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Entropy estimates for a mixture of a symmetric pair of pure signals with
a center signal. The geometric reduction to a 2 by 2 even block and one odd
eigenvalue, and the limits for analytic families, are proved in Optics.md. -/

noncomputable section
open Real
namespace OpticalGap

def dev (x a : ℝ) := x * (log x - log a) - x + a

def gain (x y z a b : ℝ) :=
  -(x*log x + y*log y + z*log z) + (a*log a + b*log b)

theorem dev_lower (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    (√x - √a)^2 ≤ dev x a := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp [dev, sq_sqrt ha.le]
  have sx := sqrt_pos.mpr h
  have sa := sqrt_pos.mpr ha
  have k := log_le_sub_one_of_pos (div_pos sa sx)
  rw [log_div sa.ne' sx.ne', log_sqrt ha.le, log_sqrt h.le] at k
  have t := mul_le_mul_of_nonneg_left k h.le
  have eq : x * (√a / √x) = √x * √a := by
    field_simp
    ring_nf
    rw [sq_sqrt h.le]
  rw [mul_sub x (√a / √x) 1, mul_one, eq] at t
  unfold dev
  nlinarith [sq_sqrt h.le, sq_sqrt ha.le]

theorem dev_upper (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) :
    dev x a ≤ (x-a)^2 / a := by
  rw [le_div_iff₀ ha]
  unfold dev
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simp [sq]
  have k := log_le_sub_one_of_pos (div_pos h ha)
  rw [log_div h.ne' ha.ne', show x / a - 1 = (x - a) / a by field_simp] at k
  have z := mul_le_mul_of_nonneg_left (le_div_iff₀ ha |>.mp k) h.le
  nlinarith

/-- Even diagonal entries before diagonalization are A and e*r.
The two even eigenvalues are A+s and e*r-s. -/
theorem shift_eq (A e r s : ℝ)
    (hdet : (A+s)*(e*r-s) = A*(e*r) - e^2*r*(1-r)) :
    s * (A-e*r+s) = e^2*r*(1-r) := by
  linarith

theorem shift_bound (A e r s : ℝ) (hs : 0 ≤ s) (hgap : 1/2 ≤ A-e*r)
    (hdet : (A+s)*(e*r-s) = A*(e*r) - e^2*r*(1-r)) :
    s ≤ 2*e^2*r := by
  nlinarith [shift_eq A e r s hdet, mul_le_mul_of_nonneg_left hgap hs,
    mul_nonneg (sq_nonneg e) (sq_nonneg r)]

/-- Exact defect. Here d = exp(-κ), r is the vacuum residual, and e
is the prior weight of the center. -/
theorem decomposition (a b d r e s x y z : ℝ)
    (ht : r * (log a - log d) = b * (log a - log b))
    (hx : x = a + e*(b-r) + s) (hy : y = b-e*b) (hz : z = e*r-s) :
    d - gain x y z a b =
      (log a - log d)*s + dev x a + dev y b + dev z d := by
  subst x y z
  unfold gain dev
  linear_combination -e * ht

theorem stability (a b d r e s x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ht : r * (log a - log d) = b * (log a - log b))
    (hx : x = a + e*(b-r) + s) (hy : y = b-e*b) (hz : z = e*r-s)
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) :
    (log a - log d)*s + (√z - √d)^2 ≤ d - gain x y z a b := by
  rw [decomposition a b d r e s x y z ht hx hy hz]
  linarith [dev_lower x a px ha, dev_lower y b py hb, dev_lower z d pz hd,
    sq_nonneg (√x - √a), sq_nonneg (√y - √b)]

theorem bound (a b d r e s x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ a) (hs : 0 ≤ s)
    (ht : r * (log a - log d) = b * (log a - log b))
    (hx : x = a + e*(b-r) + s) (hy : y = b-e*b) (hz : z = e*r-s)
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) :
    gain x y z a b ≤ d := by
  have p := mul_nonneg (sub_nonneg.mpr (log_le_log hd hd')) hs
  linarith [stability a b d r e s x y z ha hb hd ht hx hy hz px py pz,
    sq_nonneg (√z - √d)]

/-- Explicit lower bound at the analytic choice e*r=d. -/
theorem attained (a b d r e s x y z : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (ht : r * (log a - log d) = b * (log a - log b))
    (hx : x = a + e*(b-r) + s) (hy : y = b-e*b) (hz : z = e*r-s)
    (px : 0 ≤ x) (py : 0 ≤ y) (pz : 0 ≤ z) (he : e*r = d) :
    d - gain x y z a b ≤
      (log a - log d)*s + (e*(b-r)+s)^2/a + (e*b)^2/b + s^2/d := by
  rw [decomposition a b d r e s x y z ht hx hy hz]
  have ux := dev_upper x a px ha
  have uy := dev_upper y b py hb
  have uz := dev_upper z d pz hd
  rw [show x-a = e*(b-r)+s by linarith] at ux
  rw [show y-b = -(e*b) by linarith, neg_sq] at uy
  rw [show z-d = -s by linarith, neg_sq] at uz
  linarith

#print axioms dev_lower
#print axioms dev_upper
#print axioms shift_eq
#print axioms shift_bound
#print axioms decomposition
#print axioms stability
#print axioms bound
#print axioms attained
end OpticalGap
