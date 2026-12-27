import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The scalar part of the visibility bound. README.md derives the Rayleigh quotient
inequalities from a projected pure state and gives the attaining quantum example.
-/

noncomputable section
open Finset
namespace ClockSelection.Visibility

/-- Conditional pure-state bound. b is the norm squared outside the guessed
    sector for the test vector. v bounds the cross term in the Rayleigh quotient. -/
theorem pure (a e b v z : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hv : v ^ 2 ≤ b * (1 - b) * (e * (1 - e))) (hz : 0 ≤ z)
    (hi : z ≤ a * e * b + 2 * v) :
    z ^ 2 - a * e * z ≤ e * (1 - e) := by
  have he0 := mul_nonneg he (sub_nonneg.mpr he')
  by_cases h : z ≤ a * e
  · nlinarith [mul_nonneg hz (sub_nonneg.mpr h)]
  let t := a * e * b + 2 * v
  have hzt : z ^ 2 - a * e * z ≤ t ^ 2 - a * e * t := by
    have hh : z ≤ t := hi
    have ht : 0 ≤ t := hz.trans hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (add_nonneg ht (sub_nonneg.mpr (le_of_not_ge h)))]
  apply hzt.trans
  rcases eq_or_lt_of_le (mul_nonneg hb (sub_nonneg.mpr hb')) with eq | pos
  · rw [← eq, zero_mul] at hv
    have hv0 : v = 0 := by nlinarith
    dsimp [t]
    rcases mul_eq_zero.mp eq.symm with h0 | h1
    · simpa [hv0, h0] using he0
    · rw [← sub_eq_zero.mp h1, hv0]
      convert he0 using 1
      ring
  apply le_of_mul_le_mul_left _ pos
  have id : b * (1 - b) * (t ^ 2 - a * e * t) =
      v ^ 2 - (a * e * b * (1 - b) - (2 * b - 1) * v)^2 := by
    unfold t
    ring
  rw [id]
  exact (sub_le_self _ (sq_nonneg _)).trans hv

variable {I : Type*} [Fintype I]

private theorem sqmean (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) :
    (∑ i, w i * x i)^2 ≤ ∑ i, w i * x i ^ 2 := by
  let m := ∑ i, w i * x i
  have h : 0 ≤ ∑ i, (w i * x i ^ 2 - 2 * m * (w i * x i) + w i * m ^ 2) := by
    refine sum_nonneg fun i _ => ?_
    convert mul_nonneg (hw i) (sq_nonneg (x i - m)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, norm] at h
  unfold m at h
  linarith

/-- Mixing over hidden reports or pure-state decompositions preserves the same bound. -/
theorem mixture (a : ℝ) (e z w : I → ℝ) (ha : a ^ 2 ≤ 4) (hw : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (h : ∀ i, z i ^ 2 - a * e i * z i ≤ e i * (1 - e i)) :
    (∑ i, w i * z i)^2 - a * (∑ i, w i * e i) * (∑ i, w i * z i)
      ≤ (∑ i, w i * e i) * (1 - (∑ i, w i * e i)) := by
  have h1 := sqmean w (fun i => z i - a/2 * e i) hw norm
  have h2 := mul_le_mul_of_nonneg_left (sqmean w e hw norm) (sub_nonneg.mpr ha)
  have h3 : ∑ i, (4 * (w i * (z i - a/2 * e i)^2) +
      (4 - a^2) * (w i * e i^2)) ≤ ∑ i, 4 * (w i * e i) := by
    refine sum_le_sum fun i _ => ?_
    linarith [mul_le_mul_of_nonneg_left (h i) (hw i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h3
  have rewrite_sum : ∑ i, w i * (z i - a/2 * e i) =
      (∑ i, w i * z i) - a/2 * (∑ i, w i * e i) := by
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [rewrite_sum] at h1
  linarith

/-- Positive root of the quadratic. -/
theorem root (a e z : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (h : z ^ 2 - a * e * z ≤ e * (1 - e)) :
    z ≤ (a * e + Real.sqrt ((a * e)^2 + 4 * (e * (1 - e)))) / 2 := by
  have hu : 0 ≤ (a * e)^2 + 4 * (e * (1 - e)) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg he (sub_nonneg.mpr he')))
  have h2 : 2 * z - a * e ≤ Real.sqrt ((a * e)^2 + 4 * (e * (1 - e))) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hu]
    linarith
  linarith

#print axioms pure
#print axioms mixture
#print axioms root
end ClockSelection.Visibility
