import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- How much must a static source change? Work with twice total variation.
   One hidden address suffices for all one-coordinate comparisons at once. -/
noncomputable section
namespace StaticSource
open Finset
variable {L Y I : Type} [Fintype L] [Fintype Y] [Fintype I]

theorem contraction (d : L → ℝ) (K : L → Y → ℝ)
    (pos : ∀ l y, 0 ≤ K l y) (norm : ∀ l, ∑ y, K l y = 1) :
    (∑ y, |∑ l, d l * K l y|) ≤ ∑ l, |d l| := by
  calc
    _ ≤ ∑ y, ∑ l, |d l * K l y| := by
      exact sum_le_sum (fun y _ => abs_sum_le_sum_abs _ _)
    _ = ∑ l, |d l| := by
      rw [sum_comm]
      refine sum_congr rfl (fun l _ => ?_)
      simp_rw [abs_mul, abs_of_nonneg (pos l _)]
      rw [← mul_sum, norm, mul_one]

def share (p : ℝ) (a b : I → ℝ) (i : I) :=
  |a i| + b i * (p - ∑ j, |a j|)

theorem available (p : ℝ) (a b : I → ℝ) (hb : ∑ i, b i = 1) :
    ∑ i, share p a b i = p := by
  unfold share
  rw [sum_add_distrib, ← sum_mul, hb]
  ring

theorem positive {p : ℝ} (a b x : I → ℝ) (i : I)
    (hp : ∑ j, |a j| < p) (hb : 0 < b i) (hx : |x i| ≤ 1) :
    0 < share p a b i + x i * a i := by
  have h : |x i * a i| ≤ |a i| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq (one_mul _)
  have u := (neg_le_abs (x i * a i)).trans h
  unfold share
  linarith [mul_pos hb (sub_pos.mpr hp)]

theorem marginal (p : ℝ) (a b x : I → ℝ) (hb : ∑ i, b i = 1) :
    ∑ i, (share p a b i + x i * a i) = p + ∑ i, x i * a i := by
  rw [sum_add_distrib, available p a b hb]

/-- The change at a fixed output y lies in one address. Thus summing
    away that address loses no absolute mass for single-setting changes. -/
theorem tight (w a : Y → I → ℝ) (x z : I → ℝ) (i : I)
    (fixed : ∀ j, j ≠ i → x j = z j) :
    (∑ y, ∑ j, |(w y j + x j * a y j) - (w y j + z j * a y j)|) =
      ∑ y, |(∑ j, (w y j + x j * a y j)) - (∑ j, (w y j + z j * a y j))| := by
  refine sum_congr rfl (fun y _ => ?_)
  rw [← sum_sub_distrib]
  let d := fun j => (w y j + x j * a y j) - (w y j + z j * a y j)
  have h : ∀ j, j ≠ i → d j = 0 := by
    intro j hj
    simp [d, fixed j hj]
  change (∑ j, |d j|) = |∑ j, d j|
  rw [sum_eq_single i _ (by simp), sum_eq_single i _ (by simp)]
  · intro j _ hj
    exact h j hj
  · intro j _ hj
    simp [h j hj]

theorem pair_factor (w a x : ℝ) :
    (1+x)/2*(w+a) + (1-x)/2*(w-a) = w + x*a := by ring

#print axioms contraction
#print axioms available
#print axioms positive
#print axioms marginal
#print axioms tight
#print axioms pair_factor
end StaticSource
