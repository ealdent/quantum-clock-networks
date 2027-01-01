import FrozenZero

/-!
# Finite order of the frozen derivative tower

The bound works uniformly in both the evaluation and the direction
coefficients. A product of positive bounds m and n has bound m+n−1.
-/

noncomputable section
namespace Wheeler
namespace Poly
variable {L : Type}

/-- Every frozen derivative of this order or higher vanishes. -/
private def Bound (k : ℕ) (F : Poly L) : Prop :=
  ∀ (xs : List (L → ℝ)) x, k ≤ xs.length → ev x (iter xs F) = 0

variable {m n : ℕ} {F G : Poly L}

private theorem iter_vanish (h : ∀ x, ev x F = 0) (xs : List (L → ℝ)) (x : L → ℝ) :
    ev x (iter xs F) = 0 := by
  induction xs generalizing x with
  | nil => exact h x
  | cons y ys ih => exact freeze_congr x y (G := lit 0) ih

private theorem Bound.freeze_step (h : Bound (n + 1) F) (y : L → ℝ) :
    Bound n (freeze y F) := by
  intro xs x hx
  simpa only [iter_append, iter_cons, iter_nil] using
    h (xs ++ [y]) x (by simp [hx])

private theorem Bound.mul (h : Bound m F) (j : Bound n G) :
    Bound (m + n - 1) (mul F G) := by
  intro xs x hx
  induction xs using List.reverseRecOn generalizing F G m n with
  | nil =>
    simp only [List.length_nil] at hx
    rcases show m = 0 ∨ n = 0 by omega with hm | hn
    · exact mul_eq_zero_of_left (h [] x (by omega)) _
    · exact mul_eq_zero_of_right _ (j [] x (by omega))
  | append_singleton xs y ih =>
    cases m with
    | zero => exact iter_vanish (fun t => mul_eq_zero_of_left (h [] t le_rfl) _) _ _
    | succ m =>
      cases n with
      | zero => exact iter_vanish (fun t => mul_eq_zero_of_right _ (j [] t le_rfl)) _ _
      | succ n =>
        simp only [List.length_append, List.length_singleton] at hx
        rw [iter_append, iter_cons, iter_nil, freeze_mul, iter_add, ev_add,
          ih (h.freeze_step y) j (by omega), ih h (j.freeze_step y) (by omega), add_zero]

/-- One above the usual total degree computed on the polynomial syntax. -/
def frozenOrder : Poly L → ℕ
  | lit _ => 1
  | atom _ => 2
  | add F G => max (frozenOrder F) (frozenOrder G)
  | mul F G => frozenOrder F + frozenOrder G - 1

private theorem Bound.lit (r : ℝ) : Bound 1 (lit (L := L) r) := by
  intro xs x hx
  induction xs using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton xs y => simp only [iter_append, iter_cons, iter_nil, freeze_lit, iter_zero,
      ev_lit]

theorem frozenOrder_zero (F : Poly L) : ∀ (xs : List (L → ℝ)) x,
    frozenOrder F ≤ xs.length → ev x (iter xs F) = 0 := by
  change Bound (frozenOrder F) F
  induction F with
  | lit r => exact Bound.lit r
  | atom a =>
    intro xs x hx
    induction xs using List.reverseRecOn with
    | nil => simp [frozenOrder] at hx
    | append_singleton xs y =>
      simp only [frozenOrder, List.length_append, List.length_singleton] at hx
      rw [iter_append, iter_cons, iter_nil, freeze_atom]
      exact Bound.lit _ _ _ (by omega)
  | add f g h j =>
    intro xs x hx
    rw [iter_add, ev_add, h _ _ (le_trans (le_max_left _ _) hx),
      j _ _ (le_trans (le_max_right _ _) hx), add_zero]
  | mul _ _ h j => exact h.mul j

#print axioms frozenOrder_zero

end Poly

namespace Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

theorem degree_bound (C : Calculus Q L V P) (F : Poly L) :
    ∃ k : ℕ, ∀ q (vs : List V), vs.length = k → C.val q (C.frozen q vs F) = 0 := by
  refine ⟨frozenOrder F, fun q vs h => ?_⟩
  exact frozenOrder_zero F (vs.map (C.dirAt q)) _ (by rw [List.length_map, h])

#print axioms degree_bound

end Calculus
end Wheeler
