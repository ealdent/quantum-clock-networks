import FrozenDegree

/-!
# Lowering the vanishing order with a nonstationary atom

For a fixed configuration take any direction w in which u changes.
Insert copies of w before an arbitrary list of directions. Terms in
which a direction from that list hits u vanish by induction on the
length of the list. All copies of w give equal terms, leaving a
nonzero integer multiple of the derivative one order lower.
-/

noncomputable section
namespace Wheeler

private theorem Poly.iter_lit_mul {L : Type} (r : ℝ) (F : Poly L)
    (xs : List (L → ℝ)) (x : L → ℝ) :
    ev x (iter xs (mul (lit r) F)) = r * ev x (iter xs F) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [iter_cons, iter_cons, freeze_congr x y (G := mul (lit r) (iter ys F)) (fun t => ih t)]
    simp

namespace Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (u : L) (F : Poly L)

private theorem val_frozen_atom_step (xs : List V) (y : V) :
    C.val q (C.frozen q (xs ++ [y]) (mul (atom u) F)) =
      C.dirAt q y u * C.val q (C.frozen q xs F) +
        C.val q (C.frozen q xs (mul (atom u) (freeze (C.dirAt q y) F))) := by
  rw [frozen_append, frozen_cons, frozen_nil, freeze_mul, freeze_atom, frozen_add]
  exact congrArg (· + _) (iter_lit_mul (C.dirAt q y u) F (xs.map (C.dirAt q)) (C.value q))

/-- If any one omitted slot from the tail gives zero, the entire tail
acts on F. The prefix can still hit either factor. -/
private theorem val_frozen_atom_tail (ys xs : List V)
    (h : ∀ zs : List V, zs.length + 1 = xs.length →
      C.val q (C.frozen q (ys ++ zs) F) = 0) :
    C.val q (C.frozen q (ys ++ xs) (mul (atom u) F)) =
      C.val q (C.frozen q ys (mul (atom u) (C.frozen q xs F))) := by
  induction xs using List.reverseRecOn generalizing F with
  | nil => simp only [List.append_nil, frozen_nil]
  | append_singleton xs t ih =>
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h
    rw [← List.append_assoc, val_frozen_atom_step, h xs rfl, mul_zero, zero_add,
      C.frozen_append q xs [t], frozen_cons, frozen_nil]
    apply ih
    intro zs hz
    have e := h (zs ++ [t]) (by simpa only [List.length_append, List.length_singleton] using hz)
    rwa [← List.append_assoc, C.frozen_append q _ [t], frozen_cons, frozen_nil] at e

theorem frozen_atom_repeat (w : V) (j : ℕ) :
    C.val q (C.frozen q (List.replicate (j + 1) w) (mul (atom u) F)) =
      C.value q u * C.val q (C.frozen q (List.replicate (j + 1) w) F) +
        ((j : ℝ) + 1) * C.dirAt q w u * C.val q (C.frozen q (List.replicate j w) F) := by
  induction j generalizing F with
  | zero =>
    simp [val, frozen]
    ring
  | succ j ih =>
    have step (i : ℕ) : C.frozen q (List.replicate i w) (freeze (C.dirAt q w) F) =
        C.frozen q (List.replicate (i + 1) w) F := by
      rw [List.replicate_succ', frozen_append, frozen_cons, frozen_nil]
    rw [List.replicate_succ' (n := j + 1), val_frozen_atom_step, ih, step, step,
      ← List.replicate_succ']
    push_cast
    ring

theorem lower_order (k : ℕ) (w : V) (hw : C.dirAt q w u ≠ 0)
    (hf : ∀ vs : List V, vs.length = k + 1 → C.val q (C.frozen q vs F) = 0)
    (hp : ∀ vs : List V, vs.length = k + 1 →
      C.val q (C.frozen q vs (mul (atom u) F)) = 0) :
    ∀ vs : List V, vs.length = k → C.val q (C.frozen q vs F) = 0 := by
  have aux : ∀ i : ℕ, ∀ (xs : List V) (j : ℕ), xs.length = i → i + j = k →
      C.val q (C.frozen q (List.replicate j w ++ xs) F) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro xs j hi hk
      have shorter (zs : List V) (hz : zs.length + 1 = xs.length) :
          C.val q (C.frozen q (List.replicate (j + 1) w ++ zs) F) = 0 :=
        ih zs.length (by omega) zs (j + 1) rfl (by omega)
      have len : (List.replicate (j + 1) w ++ xs).length = k + 1 := by
        rw [List.length_append, List.length_replicate]
        omega
      have e := hp _ len
      rw [val_frozen_atom_tail _ _ _ _ _ _ shorter, frozen_atom_repeat,
        ← frozen_append, ← frozen_append, hf _ len, mul_zero, zero_add] at e
      have hn : (j : ℝ) + 1 ≠ 0 := by positivity
      exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hn hw)
  intro vs hv
  simpa only [List.replicate_zero, List.nil_append] using aux k vs 0 hv (Nat.add_zero _)

#print axioms frozen_atom_repeat
#print axioms lower_order

end Calculus
end Wheeler
