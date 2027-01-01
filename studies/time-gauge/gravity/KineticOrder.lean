import FrozenKinetic
import FrozenZero
import ContractionTrace

/-! # The kinetic contraction lowers polynomial order on actual functions

An order bound is stated in terms of frozen derivatives on configuration
space. This avoids assuming algebraic independence of the local integrals.
-/
noncomputable section
namespace Wheeler.Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (v : V) (F : Poly L)

theorem mixed_grad :
    C.mixed q F v = C.grad q (freeze (C.dirAt q v) F) := by
  induction F with
  | lit | atom => rfl
  | add _ _ hp hq =>
    rw [mixed, LinearMap.add_apply, hp, hq, freeze_add, grad]
  | mul f g hf hg =>
    simp only [mixed, freeze_mul, grad, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, hf, hg, C.val_freeze]
    abel

/-- A first variation of the symbol acts by an actual linear map on
one momentum leg. A global inverse or positive norm is unnecessary. -/
def Normal.Differential {C : Calculus Q L V P} (n : C.Normal) : Prop :=
  ∀ q v, ∃ B : P →ₗ[ℝ] V, ∀ p r, n.dA q v p r = C.pair p (B r)

variable {C F} {k : ℕ}

theorem zero_mixed
    (h : ∀ y (us : List V), us.length = k+2 → C.val y (C.frozen y us F) = 0)
    (z : Q) (vs : List V) (len : vs.length = k) :
    C.mixed z (C.frozen z vs F) = 0 := by
  ext u
  rw [C.mixed_grad]
  apply C.separates
  intro w
  rw [← C.val_freeze]
  exact h z (w :: u :: vs) (by simp [len])


/-- Discard a derivative which hits the contraction coefficient.
The mixed and differentiated contact traces vanish separately. -/
theorem Locality.zero_coefficient (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k+2 → C.val y (C.frozen y us F) = 0)
    {n : C.Normal} (hn : n.Differential)
    (z : Q) (w : V) (vs : List V) (len : vs.length = k) :
    evalKin (C.value z) (fun a b => C.dirAt z w (n.N a b)) (C.frozen z vs F) = 0 := by
  obtain ⟨B,hB⟩ := hn z w
  exact C.evalKin_dirAt_zero n z w _ B hB (zero_mixed h z vs len)
    (fun a => D.zero_contact h z (a :: vs) (by simp [len]))

theorem Locality.zero_kinetic_aux (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k+1 → C.val y (C.frozen y us F) = 0)
    {n : C.Normal} (hn : n.Differential)
    (z : Q) (vs ws : List V) (len : vs.length + ws.length = k) :
    C.val z (C.frozen z vs (kin n.N (C.frozen z ws F))) = 0 := by
  induction vs using List.reverseRecOn generalizing ws with
  | nil =>
    simp only [List.length_nil, zero_add] at len
    have r := (n.sym z).kin_trace (C.frozen z ws F)
    rw [zero_mixed (D.zero_next h) z ws len] at r
    exact r.unique (TraceAt.zero _)
  | append_singleton vs w ih =>
    simp only [List.length_append, List.length_singleton] at len
    have len' : (vs ++ ws).length + 1 = k := by
      simp only [List.length_append, ← len, Nat.add_right_comm vs.length ws.length 1]
    have e := D.zero_coefficient (F := F) (k := (vs ++ ws).length)
      (fun y us l => h y us (l.trans (congrArg Nat.succ len'))) hn z w (vs ++ ws) rfl
    rw [C.frozen_append, frozen] at e
    rw [C.frozen_append, frozen_cons, frozen_nil]
    unfold val
    rw [frozen, iter_kin_freeze, e, add_zero]
    exact ih (w :: ws) (by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact len)


theorem Locality.zero_kinetic (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k+1 → C.val y (C.frozen y us F) = 0)
    {n : C.Normal} (hn : n.Differential)
    (z : Q) (vs : List V) (len : vs.length = k) :
    C.val z (C.frozen z vs (kin n.N F)) = 0 :=
  D.zero_kinetic_aux h hn z vs [] (by simpa using len)

#print axioms mixed_grad
#print axioms zero_mixed
#print axioms Locality.zero_coefficient
#print axioms Locality.zero_kinetic
end Wheeler.Calculus
