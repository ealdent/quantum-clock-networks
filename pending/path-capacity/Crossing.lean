import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace PathCrossing
open Real

-- s,c are sin(m),cos(m). u,v are sin(d/2),cos(d/2) for d <= 2m.
theorem kernel_minorant (s c u v z w : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (order : c*u ≤ s*v) :
    c^2-z*w ≤ c^2*(1-2*u^2)-z*w+s*c*(2*u*v) := by
  linear_combination 2*c*u * order

theorem binary_gap (y : ℝ) (hy : 1/2 < y) (hy1 : y < 1) :
    (1-y)*log (y/(1-y)) < 2*y-1 := by
  have h : 0 < 1-y := by linarith
  have a : 1 < y/(1-y) := by rw [lt_div_iff₀ h]; linarith
  have b := log_lt_sub_one_of_pos (by linarith : 0 < y/(1-y)) a.ne'
  have z := mul_lt_mul_of_pos_left b h
  convert z using 1
  field_simp
  ring

theorem ratio_gain (r y h : ℝ) (hr : 1 < r) (hry : r*y ≤ 1)
    (hy : 1/2 < y) (hh : h < 2*y-1) :
    h < (h+log r)*(2-r) := by
  have rp : 0 < r := by linarith
  have ht : 0 < 2-r := by nlinarith
  have lg := log_le_sub_one_of_pos (inv_pos.mpr rp)
  rw [log_inv] at lg
  have low : (r-1)/r ≤ log r := by
    rw [sub_div, div_self rp.ne', one_div]
    linarith
  have b : h < (2-r)/r := by
    rw [lt_div_iff₀ rp]
    nlinarith [mul_lt_mul_of_pos_right hh rp]
  have a := mul_lt_mul_of_pos_left b (sub_pos.mpr hr)
  have c := mul_le_mul_of_nonneg_right low ht.le
  have ident : (r-1)*((2-r)/r) = (r-1)/r*(2-r) := by ring
  rw [ident] at a
  linarith

theorem strict_transition (y x U H R : ℝ)
    (hy : 1/2 < y) (hy1 : y < 1) (hx : x ≤ 1)
    (hu : 0 ≤ U) (geom : y+U < x)
    (Hpos : 0 < H)
    (cap : (1-y)*log (y/(1-y)) + log (x/y) ≤ H)
    (green : H*(y-U) ≤ R) :
    y*((1-y)*log (y/(1-y))) < R := by
  have yp : 0 < y := by linarith
  have hr : 1 < x/y := by rw [lt_div_iff₀ yp]; linarith
  have hxy : x/y*y = x := div_mul_cancel₀ x yp.ne'
  have z := ratio_gain (x/y) y _ hr (hxy.le.trans hx) hy (binary_gap y hy hy1)
  have p : 0 < 2-x/y := by rw [sub_pos, div_lt_iff₀ yp]; linarith
  have q := mul_lt_mul_of_pos_left (z.trans_le (mul_le_mul_of_nonneg_right cap p.le)) yp
  have eq : y*(H*(2-x/y)) = H*(2*y-x) := by field_simp
  rw [eq] at q
  nlinarith

end PathCrossing
#print axioms PathCrossing.kernel_minorant
#print axioms PathCrossing.binary_gap
#print axioms PathCrossing.ratio_gain
#print axioms PathCrossing.strict_transition
