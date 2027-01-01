import FrozenChain

/-!
# A frozen derivative can only use the original finite set of momenta

When the first derivative of a frozen polynomial vanishes in every
direction, differentiating that equality expresses its diagonal Hessian
as a sum of gradients. Even with moving coefficients their values lie
in the same finite-dimensional space. Locality then forces the entire
diagonal to vanish.
-/

noncomputable section
namespace Wheeler.Calculus
open Poly
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
variable (C : Calculus Q L V P) (q : Q) (v : V) (vs : List V) (F : Poly L)

/-- A finite-dimensional space independent of the frozen directions. -/
def inputs : Poly L → Submodule ℝ P
  | lit _ => ⊥
  | atom a => Submodule.span ℝ {C.momentum q a}
  | add f g | mul f g => inputs f ⊔ inputs g

theorem inputs_finite : Module.Finite ℝ (C.inputs q F) := by
  induction F with
  | lit | atom => simp only [inputs]; infer_instance
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [inputs]
    infer_instance

theorem grad_mem : C.grad q F ∈ C.inputs q F := by
  induction F with
  | lit => exact Submodule.zero_mem _
  | atom => exact Submodule.subset_span rfl
  | add _ _ hf hg =>
    exact Submodule.add_mem _ (Submodule.mem_sup_left hf) (Submodule.mem_sup_right hg)
  | mul _ _ hf hg =>
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hf))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hg))

theorem inputs_freeze (x : L → ℝ) : C.inputs q (freeze x F) ≤ C.inputs q F := by
  induction F with
  | lit | atom => exact bot_le
  | add _ _ hf hg => exact sup_le_sup hf hg
  | mul _ _ hf hg => exact sup_le (sup_le_sup hf le_rfl) (sup_le_sup le_rfl hg)

theorem inputs_frozen : C.inputs q (C.frozen q vs F) ≤ C.inputs q F := by
  induction vs with
  | nil => exact le_rfl
  | cons u us ih => exact (C.inputs_freeze q (C.frozen q us F) (C.dirAt q u)).trans ih

theorem inputs_change : C.inputs q (C.coeffChange q v vs F) ≤ C.inputs q F := by
  induction vs with
  | nil => exact bot_le
  | cons u us ih =>
    exact sup_le
      ((C.inputs_freeze q _ (C.hessAt q v u)).trans (C.inputs_frozen q us F))
      ((C.inputs_freeze q _ (C.dirAt q u)).trans ih)

theorem chain_zero (h : ∀ y, C.val y (C.frozen y vs F) = 0) :
    C.val q (C.coeffChange q v vs F) + C.val q (C.frozen q (v :: vs) F) = 0 := by
  have e := C.frozen_chain q v vs F
  simp_rw [h] at e
  exact e.unique (hasDerivAt_const _ _)

/-- Test in an arbitrary direction w. Interchanging v and w in the
purely frozen term puts both residual terms in gradient form. -/
theorem diagonal_grad (h : ∀ y w, C.val y (C.frozen y (w :: vs) F) = 0) :
    C.diagonal q (C.frozen q vs F) v =
      -(C.grad q (C.coeffChange q v vs F) + C.grad q (C.frozen q (v :: vs) F)) := by
  apply C.separate
  intro w
  have e := C.chain_zero q v (w :: vs) F (fun y => h y w)
  change C.val q (freeze (C.hessAt q v w) (C.frozen q vs F)) +
    C.val q (freeze (C.dirAt q w) (C.coeffChange q v vs F)) +
    C.val q (C.frozen q (v :: w :: vs) F) = 0 at e
  rw [C.val_hessAt, C.val_freeze, C.frozen_perm q F (List.Perm.swap w v vs),
    C.val_frozen_cons] at e
  rw [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply]
  linear_combination e

theorem diagonal_finite (h : ∀ y w, C.val y (C.frozen y (w :: vs) F) = 0) :
    Contact.FiniteRange (C.diagonal q (C.frozen q vs F)) := by
  letI := C.inputs_finite q F
  apply Submodule.finiteDimensional_of_le (S₂ := C.inputs q F)
  rintro _ ⟨v, rfl⟩
  rw [C.diagonal_grad q v vs F h]
  exact Submodule.neg_mem _ (Submodule.add_mem _
    (C.inputs_change q v vs F (C.grad_mem q _))
    (C.inputs_frozen q (v :: vs) F (C.grad_mem q _)))

variable {C} {F} {k : ℕ}

theorem Locality.zero_contact (D : C.Locality)
    (h : ∀ y (us : List V), us.length = k + 1 → C.val y (C.frozen y us F) = 0) :
    ∀ y (us : List V), us.length = k → C.diagonal y (C.frozen y us F) = 0 := by
  intro y us hu
  exact Contact.vanish D.nodiscrete (D.local_diagonal y _)
    (C.diagonal_finite y us F fun z w => h z (w :: us) (by simp only [List.length_cons, hu]))

#print axioms inputs_finite
#print axioms diagonal_grad
#print axioms diagonal_finite
#print axioms Locality.zero_contact
end Wheeler.Calculus
