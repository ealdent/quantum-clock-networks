import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Independent finite-dimensional reductions for the exchange archive.
   All labels, couplings and comparisons are undated. -/
noncomputable section
open Finset
namespace ArchiveExchange
variable {I : Type} [Fintype I]

/-- The scaled exchange strength on an output with coefficient x.
The overall scale uses the total S so that the strengths are pair products
of internal binary controls. -/
def g (S x : ℝ) := 1+S/x

theorem weightedSum (x : I → ℝ) (S : ℝ) (h : ∀ i, x i ≠ 0)
    (total : ∑ i, x i = S) :
    ∑ i, g S (x i) * x i = (Fintype.card I + 1 : ℝ) * S := by
  have point (i : I) : g S (x i) * x i = x i + S := by
    unfold g
    field_simp [h i]
  simp_rw [point, sum_add_distrib, total, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Component equation for the top eigenvector, conditional on the
    spin recoupling rule. n denotes the number of visible outputs. -/
theorem vector (x : I → ℝ) (S G n : ℝ) (h : ∀ i, x i ≠ 0)
    (total : ∑ i, x i = S) (count : n = (Fintype.card I : ℝ)) (j : I) :
    (n*G-(n+1)*g S (x j))*x j + (∑ i, g S (x i) * x i) =
    (n*G-(n+1))*x j := by
  rw [weightedSum x S h total, ← count]
  unfold g
  field_simp [h j]
  ring

/-- If a nonnegative symmetric matrix H has eigenvector u, the
    energy of the componentwise product u*f has a weighted-square form. -/
theorem groundForm (H : I → I → ℝ) (u f : I → ℝ) (L : ℝ)
    (symm : ∀ i j, H i j = H j i)
    (ev : ∀ i, ∑ j, H i j * u j = L * u i) :
    2 * ((∑ i, L * (u i * f i)^2) -
    ∑ i, ∑ j, H i j * (u i * f i) * (u j * f j)) =
    ∑ i, ∑ j, H i j * u i * u j * (f i-f j)^2 := by
  have a : (∑ i, ∑ j, H i j * u i * u j * (f i)^2) =
      ∑ i, L * (u i * f i)^2 := by
    apply sum_congr rfl
    intro i _
    calc
      _ = (∑ j, H i j * u j) * (u i * f i ^ 2) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [ev]; ring
  have b : (∑ i, ∑ j, H i j * u i * u j * (f j)^2) =
      ∑ i, L * (u i * f i)^2 := by
    rw [sum_comm, ← a]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [symm j i]
    ring
  have point (i j : I) : H i j * u i * u j * (f i-f j)^2 =
      H i j * u i * u j * (f i)^2 + H i j * u i * u j * (f j)^2 -
      2 * (H i j * (u i * f i) * (u j * f j)) := by ring
  simp_rw [point, sum_sub_distrib, sum_add_distrib, a, b, ← mul_sum]
  ring

theorem bellGain (S B x : ℝ) (hx : 1 ≤ x) (hS : 0 < S)
    (bound : B < 2*S+1) : S^2+B < (S+x)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hS.le]

theorem bellLoss (S B x : ℝ) (bound : x^2 < B) :
    (S+x)^2 < 2*(S^2+B) := by nlinarith [sq_nonneg (S-x)]

theorem labelOrder (S x y : ℝ) (hs : 0 < S) (hx : 0 < x) (hy : 0 < y) :
    (S+x)^2 ≤ (S+y)^2 ↔ x ≤ y := by
  constructor
  · intro h
    by_contra! u
    nlinarith [mul_pos (sub_pos.mpr u) (show 0 < 2*S+x+y by linarith)]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*S+x+y by linarith)]

/-- Binary weights on the principal lower sets realize exactly the
    desired comparison relation. The labels need no prior linear order. -/
def tag (R : I → I → Prop) [DecidableRel R] (t i : I) : ℝ :=
  if R t i then 2 else 1

omit [Fintype I] in
theorem realize (R : I → I → Prop) [DecidableRel R]
    (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k)
    (S : I → ℝ) (positive : ∀ t, 0 < S t) (i j : I) :
    (∀ t, (S t + tag R t i)^2 ≤ (S t + tag R t j)^2) ↔ R i j := by
  have hp (t k : I) : 0 < tag R t k := by unfold tag; split <;> norm_num
  simp_rw [fun t => labelOrder _ _ _ (positive t) (hp t i) (hp t j)]
  constructor
  · intro h
    by_contra u
    have m := h i
    simp [tag, refl i, u] at m

  · intro h t
    by_cases v : R t i
    · simp [tag, v, trans t i j v h]
    · unfold tag
      rw [if_neg v]
      split <;> norm_num

/-- A product Pauli correction is a sequence of involutive shifts.
The expectation of an increasing acceptance indicator can only drop
when shifting one partially ordered coordinate. -/
theorem shift (p f : I → ℝ) (T : Equiv.Perm I) (inv : ∀ i, T (T i) = i)
    (sorted : ∀ i, 0 ≤ (p i - p (T i)) * (f i - f (T i))) :
    (∑ i, p i * f (T i)) ≤ ∑ i, p i * f i := by
  have a : (∑ i, p (T i)*f (T i)) = ∑ i, p i*f i :=
    Equiv.sum_comp T (fun i => p i * f i)
  have b : (∑ i, p (T i)*f i) = ∑ i, p i*f (T i) := by
    simpa only [inv] using Equiv.sum_comp T (fun i => p i*f (T i))
  have c := sum_nonneg (s := univ) (fun i _ => sorted i)
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, a, b] at c
  linarith

theorem mixture {J : Type} [Fintype J] (w s : J → ℝ) (u : ℝ)
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) (hs : ∀ i, s i ≤ u) :
    ∑ i, w i * s i ≤ u := by
  calc
    _ ≤ ∑ i, w i * u := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i))
    _ = _ := by rw [← sum_mul, norm, one_mul]

#print axioms weightedSum
#print axioms vector
#print axioms groundForm
#print axioms bellGain
#print axioms bellLoss
#print axioms labelOrder
#print axioms realize
#print axioms shift
#print axioms mixture
end ArchiveExchange
