import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace RecordCapacity

variable {I Y : Type} [Fintype I] [Fintype Y]

/-- Joint weights for the two logical signs and physical display y. -/
theorem support (plus minus : Y → ℝ) (z : I → Y → ℝ) (w : I → ℝ)
    (hp : ∀ y, 0 ≤ plus y) (hm : ∀ y, 0 ≤ minus y) :
    ∑ i, w i * (∑ y, z i y * (plus y - minus y)) ≤
    ∑ y, |∑ i, w i * z i y| * (plus y + minus y) := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_mul]
  generalize (∑ i, w i * z i y) = a
  nlinarith only [mul_le_mul_of_nonneg_right (le_abs_self a) (hp y),
    mul_le_mul_of_nonneg_right (neg_le_abs a) (hm y)]

/-- If there are no ties, a near-optimum score controls the total weight of
    erroneous joint decodes. m is the unweighted sum of the display signs. -/
def error (p q m : ℝ) := if 0 ≤ m then q else p

theorem point (p q m : ℝ) (p0 : 0 ≤ p) (q0 : 0 ≤ q) (margin : 1 ≤ |m|) :
    2*error p q m ≤ |m| *(p+q)-m*(p-q) := by
  unfold error
  split
  next h =>
    rw [abs_of_nonneg h] at *
    nlinarith
  next h =>
    rw [abs_of_neg (lt_of_not_ge h)] at *
    nlinarith

theorem robust (plus minus m : Y → ℝ)
    (hp : ∀ y, 0 ≤ plus y) (hm : ∀ y, 0 ≤ minus y) (gap : ∀ y, 1 ≤ |m y|) :
    2*∑ y, error (plus y) (minus y) (m y) ≤
      (∑ y, |m y| *(plus y+minus y)) - ∑ y, m y*(plus y-minus y) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (fun y _ => point _ _ _ (hp y) (hm y) (gap y))

/-- Scores under a one-register sign flip. x and y are the conditional
    success probabilities for the two possible values of that register. -/
theorem pivotal (x y : ℝ) (monotone : y ≤ x) :
    |x-y| = ((2*x-1) - (2*y-1))/2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr monotone)]
  ring

/-- Reversible randomization inside the editable set. The row and column
    sums are equal to the same reference distribution. -/
theorem editBound (m : I → I → ℝ) (p f : I → ℝ) (c : ℝ)
    (pos : ∀ i j, 0 ≤ m i j) (rows : ∀ i, ∑ j, m i j = p i)
    (cols : ∀ j, ∑ i, m i j = p j) :
    ∑ i, ∑ j, m i j * |f i - f j| ≤ 2*∑ i, p i * |f i-c| := by
  calc
    _ ≤ ∑ i, ∑ j, (m i j * |f i-c| + m i j * |f j-c|) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (pos i j)
      simpa using (abs_sub_le (f i) c (f j)).trans_eq
        (by rw [abs_sub_comm c (f j)] : |f i-c| + |c-f j| = |f i-c| + |f j-c|)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => m i j * |f j - c|)]
      simp_rw [← sum_mul, rows, cols, two_mul]

/-- For the family of response models let r be the wrong/right amplitude
    ratio at L, u the additional ratio at R, z the correct R/L ratio. -/
theorem gain (r u z : ℝ) (hr : 0 < r) (hr' : r < 1) (hu : 0 < u)
    (hu' : u < 1) (hz : 0 < z)
    (eq : 1-r^2 = z^2*(1-r^2*u)) :
    (r*u)^2 < r^2 ∧ z^2*(1-(r*u)^2) < 2*(1-r^2) := by
  have h : 0 < 1-r^2 := by nlinarith
  have k : 0 < 1-r^2 + (r*(1-u))^2 := by linarith [sq_nonneg (r*(1-u))]
  refine ⟨?_, ?_⟩
  · rw [mul_pow]
    nlinarith only [mul_lt_mul_of_pos_left (show u^2 < 1 by nlinarith) (sq_pos_of_pos hr)]
  · rw [eq]
    nlinarith only [mul_pos (sq_pos_of_pos hz) k]

#print axioms support
#print axioms point
#print axioms robust
#print axioms pivotal
#print axioms editBound
#print axioms gain
end RecordCapacity
