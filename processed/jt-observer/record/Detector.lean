import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace JTPointer

/-- Four labels with probabilities a,b,b,a. The one-bit marginal is
    completely mixed. Even the joint state is full rank for r<1. -/
theorem full_support (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    let a := (1+r)/4
    let b := (1-r)/4
    0 < a ∧ 0 < b ∧ a+b=1/2 ∧ 2*a-2*b=r := by
  dsimp
  constructor
  · positivity
  constructor
  · linarith
  constructor <;> ring

/-- A real rank-balanced pointer at a fixed value of the detector field.
    Its two-dimensional blocks square to I. -/
def block (z w : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (z*x.1+w*x.2, w*x.1-z*x.2)

theorem sharp (z w : ℝ) (h : z^2+w^2=1) (x : ℝ × ℝ) :
    block z w (block z w x) = x := by
  ext <;> simp only [block] <;>
    first | linarith only [congrArg (· * x.1) h] | linarith only [congrArg (· * x.2) h]

/-- A balanced readout projector has trace 2. Only the total mass t
    in the two largest eigenspaces matters, with 0 ≤ t ≤ 2. -/
theorem projection (r t : ℝ) (hr : 0 ≤ r) (lo : 0 ≤ t) (hi : t ≤ 2) :
    let p := t*((1+r)/4) + (2-t)*((1-r)/4)
    (1-r)/2 ≤ p ∧ p ≤ (1+r)/2 := by
  dsimp
  constructor <;> nlinarith

theorem contrast (r d p : ℝ)
    (lo : (1-r)/2 ≤ p) (hi : p ≤ (1+r)/2) :
    d*(p-1/2) ≤ r/2*|d| := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_nonpos h]
    nlinarith

theorem optimum (r d : ℝ) :
    d*((if 0 ≤ d then (1+r)/2 else (1-r)/2)-1/2) = r/2*|d| := by
  split
  next h => rw [abs_of_nonneg h]; ring
  next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem total {ι : Type} [Fintype ι] (r : ℝ) (d p : ι → ℝ)
    (norm : ∑ i, d i = 0)
    (lo : ∀ i, (1-r)/2 ≤ p i) (hi : ∀ i, p i ≤ (1+r)/2) :
    1/2 + (∑ i, d i*p i)/2 ≤ 1/2 + r*(∑ i, |d i|)/4 := by
  have t := sum_le_sum (s:=univ)
    (fun i _ => contrast r (d i) (p i) (lo i) (hi i))
  simp_rw [mul_sub] at t
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, norm] at t
  linarith

/-- B is a squared clipping radius. A symmetric kick has an
    unavoidable clipped moment independently of the unknown offset. -/
theorem clipped (B x k : ℝ) (hB : 0 ≤ B) :
    2*min (k^2) (B/2) ≤ min ((x+k)^2) B + min ((x-k)^2) B := by
  have l := min_le_left (k^2) (B/2)
  have u := min_le_right (k^2) (B/2)
  rcases le_total ((x+k)^2) B with h|h <;>
      rcases le_total ((x-k)^2) B with j|j <;>
      first | rw [min_eq_left h, min_eq_left j]; nlinarith [sq_nonneg x]
            | rw [min_eq_right h, min_eq_right j]; linarith
            | rw [min_eq_right h, min_eq_left j]; nlinarith [sq_nonneg (x-k)]
            | rw [min_eq_left h, min_eq_right j]; nlinarith [sq_nonneg (x+k)]


theorem advantage (V L B m n r : ℝ) (room : V < L)
    (lo : m ≤ V) (hi : L ≤ n) (rad : 0 < B) (pos : 0 < r) :
    1/2 < 1/2 + r*(n-m)/(2*B) := by
  have diff : 0 < n-m := by linarith
  exact lt_add_of_pos_right _ (by positivity)

theorem overlap (e v w : ℝ) (mix : w*v=v-e) :
    w*(v+e)+(1-w)*e = v := by linarith

#print axioms full_support
#print axioms sharp
#print axioms projection
#print axioms contrast
#print axioms optimum
#print axioms total
#print axioms clipped
#print axioms advantage
#print axioms overlap
end JTPointer
