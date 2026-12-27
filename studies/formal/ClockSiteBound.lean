import Formal.ClockSiteQuadratic

/-!
The loss beyond the quadratic form has an explicit fourth-order
bound along its best direction. This gives constructive settings,
including arbitrarily close to the visibility threshold.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n : ℕ} {b : ℝ} (a : 2 < n) (h : 0 ≤ b) (l : b ≤ 1)

def strength (n : ℕ) (b : ℝ) := discriminant n b / (b+R n)
def slope (n : ℕ) (b : ℝ) := b / (b+R n)
def trial (n : ℕ) (b : ℝ) := strength n b / (2*(K n+5))

include a h
theorem strength_eq : strength n b = K n*b-2 + K n*b*slope n b := by
  have k := divisor a h
  unfold strength discriminant slope
  field_simp

theorem slope_bounds : 0 ≤ slope n b ∧ slope n b ≤ 1 := by
  have k := divisor a h
  have d : 0 < R n := by unfold R; linarith [span a]
  exact ⟨div_nonneg h k.le,(div_le_one k).mpr (le_add_of_nonneg_right d.le)⟩

include l

theorem slope_control : R n * slope n b ^ 2 ≤ 1 := by
  have p : 0 < R n := by unfold R; linarith [span a]
  have d := slope_bounds a h
  have k := divisor a h
  refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one d.1 d.2 (by decide : 2 ≠ 0)) p.le).trans ?_
  unfold slope
  rw [← mul_div_assoc,div_le_one k]
  linarith [mul_le_of_le_one_right p.le l]

theorem trial_range (p : 0 < discriminant n b) : 0 < trial n b ∧ trial n b ≤ 1 := by
  have d := span a
  have k : 0 < 2*(K n+5) := by linarith
  refine ⟨div_pos (div_pos p (divisor a h)) k, (div_le_one k).mpr ?_⟩
  rw [strength_eq a h]
  have r := mul_le_of_le_one_right (by linarith : 0 ≤ K n) l
  have u := mul_le_of_le_one_right (mul_nonneg (by linarith : 0 ≤ K n) h) (slope_bounds a h).2
  linarith

omit a h l in
theorem loss {m y z : ℝ} (a : 2 < n) (w : 0 ≤ y) (d : y ≤ z)
    (v : z ≤ m) (r : R n*y ≤ m) :
    2*z^2 + K n*(y-z)^2 + K n*(K n-1)/3*y^2 ≤ (K n+5)*m^2 := by
  have k := span a
  have p : 0 ≤ R n := by unfold R; linarith
  have t : K n*(K n-1)/3 ≤ 3*R n^2 := by unfold R; nlinarith
  have s : K n*(K n-1)/3*y^2 ≤ 3*m^2 := by
    calc
      _ ≤ 3*R n^2*y^2 := mul_le_mul_of_nonneg_right t (sq_nonneg _)
      _ = 3*(R n*y)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg p w) r 2) (by norm_num)
  have e : 0 ≤ z := w.trans d
  have b : (y-z)^2 ≤ m^2 := by rw [← neg_sq,neg_sub]; gcongr <;> linarith
  have c := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ K n)
  nlinarith [pow_le_pow_left₀ e v 2]

open scoped Real
omit a h l in
theorem deficit {s m : ℝ} (p : s^2 ≤ m) (v : m ≤ 1) :
    0 ≤ 1-√(1-s^2) ∧ 1-√(1-s^2) ≤ s^2 := by
  have k := Real.sqrt_nonneg (1-s^2)
  have d := Real.sq_sqrt (sub_nonneg.mpr (p.trans v))
  have r : √(1-s^2) ≤ 1 := by nlinarith [sq_nonneg s]
  constructor
  · linarith
  nlinarith

end ClockNetwork.EdgeBell
