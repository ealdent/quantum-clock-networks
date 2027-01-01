import Weave

/- Fractions with poles at given points. -/
namespace Poles
open Weave

/-- A fraction that takes the value one far away and has a pole at every given point. -/
noncomputable def ratio (B : Finset Right) (t : ℂ) : ℂ := ∏ k ∈ B, (t - k.1 - 2) / (t - k.1)

/-- The weight of a point among others. -/
noncomputable def weight (B : Finset Right) (u : Right) : ℂ := ratio (B.erase u) u.1

theorem apart {u k : Right} (h : u ≠ k) : u.1 - k.1 ≠ 0 := fun e => h (Subtype.ext (sub_eq_zero.mp e))

variable [DecidableEq Right]

theorem weight_eq (B : Finset Right) (u : Right) : weight B u = ratio (B.erase u) u.1 := by
  unfold weight
  congr!

theorem ratio_insert {B : Finset Right} {x : Right} (h : x ∉ B) (t : ℂ) : ratio (insert x B) t = (t - x.1 - 2) / (t - x.1) * ratio B t := Finset.prod_insert h

theorem weight_new {B : Finset Right} {x : Right} (h : x ∉ B) : weight (insert x B) x = ratio B x.1 := by rw [weight_eq, Finset.erase_insert h]

theorem weight_old {B : Finset Right} {x u : Right} (h : x ∉ B) (hu : u ∈ B) : weight (insert x B) u = (u.1 - x.1 - 2) / (u.1 - x.1) * weight B u := by
  have ne : x ≠ u := fun e => h (e ▸ hu)
  rw [weight_eq, weight_eq, Finset.erase_insert_of_ne ne, ratio_insert fun m => h (Finset.mem_of_mem_erase m)]

/-- The fraction is a sum over its poles. -/
theorem poles (B : Finset Right) {t : ℂ} (ht : ∀ u ∈ B, t - u.1 ≠ 0) : ratio B t = 1 - ∑ u ∈ B, 2 * weight B u / (t - u.1) := by
  induction B using Finset.induction_on generalizing t with
  | empty => simp [ratio]
  | insert x B h ih =>
    have tx := ht x (Finset.mem_insert_self x B)
    have tB : ∀ u ∈ B, t - u.1 ≠ 0 := fun u hu => ht u (Finset.mem_insert_of_mem hu)
    have xB : ∀ u ∈ B, x.1 - u.1 ≠ 0 := fun u hu => apart fun e => h (e ▸ hu)
    rw [ratio_insert h, Finset.sum_insert h, weight_new h, ih tB, ih xB]
    have e : ∑ u ∈ B, 2 * weight (insert x B) u / (t - u.1) = ∑ u ∈ B, 2 * weight B u / (t - u.1) - 2 / (t - x.1) * ∑ u ∈ B, 2 * weight B u / (t - u.1) + 2 / (t - x.1) * ∑ u ∈ B, 2 * weight B u / (x.1 - u.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [weight_old h hu]
      have a := tB u hu
      have b := xB u hu
      have c : u.1 - x.1 ≠ 0 := fun e => b (by rw [← neg_sub, e, neg_zero])
      field_simp
      ring
    rw [e]
    field_simp
    ring

/-- Two values of the fraction. -/
theorem poles_two (B : Finset Right) {t r : ℂ} (ht : ∀ u ∈ B, t - u.1 ≠ 0) (hr : ∀ u ∈ B, r - u.1 ≠ 0) : (r - t) * ∑ u ∈ B, 2 * weight B u / ((t - u.1) * (r - u.1)) = ratio B r - ratio B t := by
  rw [poles B ht, poles B hr, Finset.mul_sum, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have a := ht u hu
  have b := hr u hu
  field_simp
  ring

#print axioms apart
#print axioms weight_eq
#print axioms ratio_insert
#print axioms weight_new
#print axioms weight_old
#print axioms poles
#print axioms poles_two
end Poles
