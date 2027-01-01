import FrozenContact

/-!
# Vanishing of every frozen derivative of a null polynomial

Differentiation of the polynomial together with its direction
coefficients introduces one Hessian per coefficient term. Moving
the Hessian to the front by permutation makes each such term the
pairing of a diagonal Hessian. Finite range and locality have already
forced that diagonal to vanish. Only the next frozen derivative remains.
-/

noncomputable section
namespace Wheeler
namespace Poly
variable {L : Type}

theorem iter_zero (xs : List (L → ℝ)) : iter xs (lit 0) = lit 0 := by
  induction xs <;> simp_all

theorem iter_add (xs : List (L → ℝ)) (F G : Poly L) :
    iter xs (add F G) = add (iter xs F) (iter xs G) := by
  induction xs <;> simp_all

end Poly

namespace Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (vs ws : List V) (F G : Poly L)

theorem frozen_append :
    C.frozen q (vs ++ ws) F = C.frozen q vs (C.frozen q ws F) := by
  rw [frozen, List.map_append, iter_append]
  rfl

theorem frozen_add :
    C.frozen q vs (add F G) = add (C.frozen q vs F) (C.frozen q vs G) :=
  iter_add _ _ _

/-- Move a distinguished coefficient across any number of frozen slots.
It can be an arbitrary function on the atomic labels. -/
theorem move_freeze (x : L → ℝ) :
    C.val q (C.frozen q ws (freeze x (C.frozen q vs F))) =
      C.val q (freeze x (C.frozen q (ws ++ vs) F)) := by
  have e := iter_perm (C.value q) F
    (List.perm_middle (a := x) (l₁ := ws.map (C.dirAt q)) (l₂ := vs.map (C.dirAt q)))
  simpa only [val, frozen, List.map_append, iter_append, iter_cons] using e

variable {C F} {k : ℕ}

/-- Vanishing at order k suffices to discard every differentiated
coefficient term at that order, including after arbitrary further
frozen slots completing the list to length k. -/
theorem Locality.zero_change (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k → C.val y (C.frozen y us F) = 0)
    (q : Q) (v : V) (vs ws : List V) (len : ws.length + vs.length = k) :
    C.val q (C.frozen q ws (C.coeffChange q v vs F)) = 0 := by
  induction vs generalizing ws with
  | nil => simp only [coeffChange, frozen, iter_zero, val, ev_lit]
  | cons u us ih =>
    have len' : (ws ++ us).length + 1 = k := by
      rw [List.length_append]
      simpa only [List.length_cons, ← Nat.add_assoc] using len
    have hd := D.zero_contact (k := (ws ++ us).length) (F := F)
      (fun y ts ht => h y ts (ht.trans len')) q (ws ++ us) rfl
    rw [coeffChange, C.frozen_add]
    change C.val q (C.frozen q ws (freeze (C.hessAt q v u) (C.frozen q us F))) +
      C.val q (C.frozen q ws (C.frozen q [u] (C.coeffChange q v us F))) = 0
    rw [C.move_freeze, C.val_hessAt, hd, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, zero_add, ← C.frozen_append]
    apply ih
    rw [List.length_append, List.length_singleton, Nat.add_right_comm, ← List.length_append]
    exact len'

/-- One step in the hierarchy. This includes the case k = 0. -/
theorem Locality.zero_next (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k → C.val y (C.frozen y us F) = 0) :
    ∀ y (us : List V), us.length = k + 1 → C.val y (C.frozen y us F) = 0 := by
  rintro y (_ | ⟨v,vs⟩) len
  · simp at len
  · have hv : vs.length = k := Nat.succ.inj len
    have e := C.chain_zero y v vs F fun z => h z vs hv
    have e₀ : C.val y (C.coeffChange y v vs F) = 0 :=
      D.zero_change h y v vs [] (by simp [hv])
    rwa [e₀, zero_add] at e

/-- Every order of frozen variation descends on null polynomials. -/
theorem Locality.zero_frozen (D : C.Locality) (h : ∀ y, C.val y F = 0)
    (q : Q) (vs : List V) : C.val q (C.frozen q vs F) = 0 := by
  suffices ∀ n, ∀ y (us : List V), us.length = n → C.val y (C.frozen y us F) = 0 from
    this vs.length q vs rfl
  intro n
  induction n with
  | zero =>
    intro y us hu
    rw [List.length_eq_zero_iff.mp hu, frozen_nil, h]
  | succ n ih => exact D.zero_next ih

theorem Locality.zero_frozen_grad (D : C.Locality) (h : ∀ y, C.val y F = 0)
    (q : Q) (vs : List V) : C.grad q (C.frozen q vs F) = 0 := by
  apply C.separates
  intro v
  rw [← C.val_frozen_cons]
  exact D.zero_frozen h q _

theorem Locality.zero_frozen_diagonal (D : C.Locality) (h : ∀ y, C.val y F = 0)
    (q : Q) (vs : List V) : C.diagonal q (C.frozen q vs F) = 0 :=
  D.zero_contact (k := vs.length) (fun y us _ => D.zero_frozen h y us) q vs rfl

#print axioms move_freeze
#print axioms Locality.zero_change
#print axioms Locality.zero_next
#print axioms Locality.zero_frozen
#print axioms Locality.zero_frozen_grad
#print axioms Locality.zero_frozen_diagonal
end Calculus
end Wheeler
