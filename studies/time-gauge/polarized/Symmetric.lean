import Shift

/- The operators that take letters away have an order, too. From this order it follows that the metric on the axis, `M^{ab} = Σ_c T₊^{ac} T₋^{bc}` at one instant, does not change when `a` and `b` change places. -/
namespace Symmetric
open Swaps Mirror Weave Entries Relations Conjugate Shift

/-- A state is known by its overlaps. -/
theorem known {q r : State} (h : ∀ p, product p q = product p r) : q = r := by
  obtain ⟨s, rfl⟩ := state_surjective q
  obtain ⟨t, rfl⟩ := state_surjective r
  refine state_eq.mpr fun u => ?_
  have := h (state u)
  rw [product_state, product_state] at this
  rw [map_sub, this, sub_self]

theorem product_lower (a b : Bool) (z : Right) (p q : State) : product p (lower a b z q) = product (entry a b z p) q := (product_entry a b z p q).symm

/-- The order of two letters that are taken away. -/
theorem lower_order (z x : Right) (a b c d : Bool) (q : State) : (z.1 - x.1) • lower a b z (lower c d x q) + lower a d z (lower c b x q) = (z.1 - x.1) • lower c d x (lower a b z q) + lower a d x (lower c b z q) := known fun p => by
  have h := congrArg (fun v => product v q) (order z x a b c d p)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h
  simp only [map_add, map_smul, product_lower]
  exact h.symm

/-- The same, solved for one order. -/
theorem lower_swap {z x : Right} {s : ℂ} (e : s = z.1 - x.1) (n : s ^ 2 - 1 ≠ 0) (a b c d : Bool) (q : State) :
    lower a b z (lower c d x q) = (s ^ 2 - 1)⁻¹ • (s • (s • lower c d x (lower a b z q) + lower a d x (lower c b z q)) - (s • lower c b x (lower a d z q) + lower a b x (lower c d z q))) := by
  have h := lower_order z x a b c d q
  have h' := lower_order z x a d c b q
  rw [← e] at h h'
  refine (eq_inv_smul_iff₀ n).mpr ?_
  rw [← h, ← h']
  module

/-- The part of the metric that changes sign when its two directions change places. One letter is taken away at `X` on the left, one at `Y` on the right, and the right state is moved by `k`. -/
noncomputable def skew (k : Ahead) (X Y : Right) (q r : State) : ℂ :=
  ∑ c, (product (lower false c X q) (move k (lower true c Y r)) - product (lower true c X q) (move k (lower false c Y r)))

theorem skew_vac (k : Ahead) (X Y : Right) (q : State) : skew k X Y q vac = 0 := by
  have a : ∀ a b : Bool, product (lower a b X q) vac = product q (entry a b X vac) := fun a b => by rw [product_comm, product_lower, product_comm]
  simp only [skew, lower_vac, Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_zero, move_vac, a, off]
  ring

/-- **The skew part commutes with every letter.** -/
theorem skew_entry {k : Ahead} {X Y : Right} (e : X.1 + Y.1 = k.1) (c d : Bool) (z : Right) (q r : State) : skew k X Y q (entry c d z r) = skew k X Y (lower c d (shifted k z) q) r := by
  set s := Y.1 + z.1 with hs
  have n : s ^ 2 - 1 ≠ 0 := square_ne Y z
  have es : s = (shifted k z).1 - X.1 := by
    show s = z.1 + k.1 - X.1
    rw [← e, hs]
    ring
  have m : ∀ (p : State) (a b : Bool) (t : State), product p (entry a b (shifted k z) t) = product (lower a b (shifted k z) p) t := fun p a b t => by rw [product_comm, product_entry, product_comm]
  cases c <;> cases d <;>
  · simp only [skew, exchange, ← hs, Fintype.sum_bool, if_true, reduceCtorEq, if_false, map_add, map_smul, map_zero, move_entry, m, lower_swap es n, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub, smul_eq_mul]
    field_simp
    ring

/-- **At one instant the skew part is zero.** -/
theorem skew_zero {k : Ahead} {X Y : Right} (e : X.1 + Y.1 = k.1) (q r : State) : skew k X Y q r = 0 := by
  obtain ⟨s, rfl⟩ := state_surjective r
  induction s using every generalizing q with
  | zero => simp [skew]
  | add x y hx hy =>
    have : skew k X Y q (state (x + y)) = skew k X Y q (state x) + skew k X Y q (state y) := by
      simp only [skew, map_add, Fintype.sum_bool]
      ring
    rw [this, hx, hy, add_zero]
  | mul a x hx =>
    have : skew k X Y q (state (a • x)) = a * skew k X Y q (state x) := by
      simp only [skew, map_smul, Fintype.sum_bool, smul_eq_mul]
      ring
    rw [this, hx, mul_zero]
  | one w =>
    induction w generalizing q with
    | nil => exact skew_vac k X Y q
    | cons l r ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      rw [← put_word, ← entry_state, skew_entry e]
      exact ih _

#print axioms known
#print axioms product_lower
#print axioms lower_order
#print axioms lower_swap
#print axioms skew_vac
#print axioms skew_entry
#print axioms skew_zero
end Symmetric
