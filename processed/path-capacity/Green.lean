import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace PathGreen
open Finset
variable {ι : Type*} [Fintype ι]

theorem ratio_pair (x y w : ℝ) (hx : 0 < x) (hy : 0 < y) (hw : 0 ≤ w) :
    2*w ≤ w*y/x + w*x/y := by
  field_simp
  nlinarith [mul_nonneg hw (sq_nonneg (x-y))]

-- W i j = p_i p_j K_ij. No spectral theorem required here.
theorem rayleigh (W : ι → ι → ℝ) (p f : ι → ℝ) (r : ℝ)
    (sym : ∀ i j, W i j = W j i) (pos : ∀ i j, 0 ≤ W i j)
    (hf : ∀ i, 0 < f i) (mass : ∑ i, p i = 1)
    (eig : ∀ i, ∑ j, W i j * f j = r * p i * f i) :
    ∑ i, ∑ j, W i j ≤ r := by
  have ev : ∑ i, ∑ j, W i j * f j / f i = r := by
    have row (i : ι) : ∑ j, W i j * f j / f i = r * p i := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, eig, mul_assoc, mul_inv_cancel₀ (hf i).ne', mul_one]
    simp_rw [row]
    rw [← mul_sum, mass, mul_one]
  have rev : ∑ i, ∑ j, W i j * f i / f j = r := by
    rw [sum_comm, ← ev]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym i j]
  have h : ∑ i, ∑ j, 2 * W i j ≤
      ∑ i, ∑ j, (W i j * f j / f i + W i j * f i / f j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      ratio_pair _ _ _ (hf i) (hf j) (pos i j)
  simp only [← mul_sum, sum_add_distrib] at h
  rw [ev,rev] at h
  linarith

theorem lower_moment (W : ι → ι → ℝ) (p z : ι → ℝ) (y : ℝ)
    (mass : ∑ i, p i = 1)
    (bound : ∀ i j, p i * p j * (y - z i * z j) ≤ W i j) :
    y - (∑ i, p i*z i)^2 ≤ ∑ i, ∑ j, W i j := by
  have h : ∑ i, ∑ j, (y*p i*p j - p i*z i*(p j*z j)) ≤ ∑ i, ∑ j, W i j :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by
      linear_combination bound i j
  simp only [sum_sub_distrib, ← mul_sum, mass, mul_one, ← sum_mul] at h
  simpa only [pow_two] using h

end PathGreen
#print axioms PathGreen.ratio_pair
#print axioms PathGreen.rayleigh
#print axioms PathGreen.lower_moment
