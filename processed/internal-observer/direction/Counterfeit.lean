import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace BlindRecord

/-- Expansion coefficients include the square root of the input ensemble weight.
    Columns are principal input pairs. Each row gathers the squared norms in
    one output solution direction. j also indexes environment coordinates
    within a column, avoiding any assumption on their count. -/
theorem balance {I J : Type} [Fintype I] [Fintype J]
    (w c : I → ℝ) (a b : I → I → J → ℝ)
    (left : ∀ k, ∑ i, ∑ j, (a k i j)^2 = w k)
    (right : ∀ k, ∑ i, ∑ j, (b k i j)^2 = w k)
    (iso : ∀ i, ∑ k, c k * (∑ j, a k i j * b k i j) = c i * w i) :
    ∑ k, c k * (∑ i, ∑ j, (a k i j - b k i j)^2) = 0 := by
  have aux : ∀ k, ∑ i, ∑ j, (a k i j-b k i j)^2 =
      w k+w k-2*(∑ i, ∑ j, a k i j*b k i j) := by
    intro k
    calc
      _ = ∑ i, ∑ j, ((a k i j)^2+(b k i j)^2-2*(a k i j*b k i j)) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, left, right]
  simp_rw [aux, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  have cross : (∑ k, c k * (2 * ∑ i, ∑ j, a k i j * b k i j)) =
      2 * (∑ i, c i * w i) := by
    calc
      _ = 2 * (∑ k, ∑ i, c k * ∑ j, a k i j * b k i j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [← mul_sum]
        ring
      _ = _ := by
        rw [sum_comm]
        simp_rw [iso]
  rw [cross, two_mul, sub_self]

theorem vanish {I : Type} [Fintype I] (f : I → ℝ)
    (pos : ∀ i, 0 ≤ f i) (cancel : ∑ i, f i = 0) (i : I) : f i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun k _ => pos k)).mp cancel i (mem_univ i)

theorem noInformation {I J : Type} [Fintype I] [Fintype J]
    (w c : I → ℝ) (a b : I → I → J → ℝ) (hc : ∀ k, 0 < c k)
    (left : ∀ k, ∑ i, ∑ j, (a k i j)^2 = w k)
    (right : ∀ k, ∑ i, ∑ j, (b k i j)^2 = w k)
    (iso : ∀ i, ∑ k, c k * (∑ j, a k i j * b k i j) = c i * w i)
    (k i : I) (j : J) : a k i j = b k i j := by
  have e := balance w c a b left right iso
  have pos : ∀ k i, 0 ≤ ∑ j, (a k i j - b k i j)^2 := by
    intro k i
    exact sum_nonneg fun _ _ => sq_nonneg _
  have z := vanish _ (fun k => mul_nonneg (hc k).le
    (sum_nonneg fun i _ => pos k i)) e k
  have u := (mul_eq_zero.mp z).resolve_left (hc k).ne'
  have v := vanish _ (pos k) u i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (vanish _ (fun j => sq_nonneg _) v j))

/-- The off-sector pieces of a projection must support the contrast
    between its probabilities on two corresponding principal rays. -/
theorem cost (c s a b x y p q : ℝ) (split : c*(p-q)=x-y)
    (left : x^2 ≤ s^2*a^2) (right : y^2 ≤ s^2*b^2) :
    c^2*(p-q)^2 ≤ 2*s^2*(a^2+b^2) := by
  rw [← mul_pow, split]
  nlinarith only [left,right,sq_nonneg (x+y)]

theorem optimumCost (c s a b : ℝ) (sep : 0 < s)
    (h : c^2*s^2 ≤ 2*s^2*(a^2+b^2)) :
    c^2/2 ≤ a^2+b^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos sep)
  nlinarith only [h]

theorem projection (c s : ℝ) (unit : c^2+s^2=1) :
    ((1+s)/2)*(1-(1+s)/2) + ((1-s)/2)*(1-(1-s)/2) = c^2/2 := by linarith

theorem exactCost :
    (((37:ℝ)/45)^2 + 5*(1/45)^2 + 2*(19/45)^2)/32 = 131/4050 := by norm_num

/-- Entrywise consequence of intertwining the two sector projections. -/
theorem intertwine (ci cj x y : ℝ) (hi : 0 < ci) (hj : 0 < cj)
    (p : ci*x = cj*y) (q : cj*x = ci*y) : x = y := by
  have h : (ci+cj)*(x-y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (add_pos hi hj).ne')

/-- A decision effect supported only on the memory commutes with each
    sector projection. Its extraction of one eigenvector from an allowed
    combination forces that eigenvector to be in the same sector. -/
theorem extracted {E : Type} [AddCommGroup E] [Module ℝ E]
    (P F : E →ₗ[ℝ] E) (x y : E) (a b : ℝ) (ha : a ≠ 0)
    (comm : ∀ u, P (F u) = F (P u)) (hit : F x = x) (miss : F y = 0)
    (valid : P (a • x + b • y) = a • x + b • y) : P x = x := by
  have h := comm (a • x + b • y)
  rw [valid] at h
  simp only [map_add, map_smul, hit, miss, smul_zero, add_zero] at h
  simpa [smul_smul, ha] using congrArg (fun z : E => a⁻¹ • z) h

theorem threshold (n r : ℕ) : 48*r ≤ 16*n ↔ 3*r ≤ n := by omega

#print axioms intertwine
#print axioms extracted
#print axioms threshold
#print axioms balance
#print axioms vanish
#print axioms noInformation
#print axioms cost
#print axioms optimumCost
#print axioms projection
#print axioms exactCost
end BlindRecord
