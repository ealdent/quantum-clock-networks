import FrozenContact
import MetricOperators

/-! # Inserting a transformed label into one atom at a time

Leave the values of all undifferentiated atoms alone. The inserted
label may be different from the original in both its momentum and its
contact Hessian. This permits iteration of a vector field within one
slot of a polynomial identity. -/
noncomputable section
namespace Wheeler.Calculus.Insertion
open Poly
set_option maxHeartbeats 850000
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  (C : Calculus Q L V P) (q : Q) (u : L → L) (v w : V) (F : Poly L)

def push {M : Type} [AddCommGroup M] [Module ℝ M] (m : L → M) : Poly L → M
  | lit _ => 0
  | atom a => m a
  | add f g => push m f + push m g
  | mul f g => C.val q g • push m f + C.val q f • push m g

def mom (p : Poly L) := push C q (C.momentum q ∘ u) p

def contact (p : Poly L) := push C q (C.hessian q ∘ u) p

def span : Poly L → Submodule ℝ P
  | lit _ => ⊥
  | atom a => Submodule.span ℝ {C.momentum q (u a)}
  | add f g | mul f g => span f ⊔ span g

theorem finite_span : Module.Finite ℝ (span C q u F) := by
  induction F with
  | lit | atom => simp only [span]; infer_instance
  | add _ _ hf hg | mul _ _ hf hg => simp only [span]; infer_instance

theorem mem_span : mom C q u F ∈ span C q u F := by
  unfold mom
  induction F with
  | lit => exact Submodule.zero_mem _
  | atom a => exact Submodule.subset_span rfl
  | add _ _ hf hg =>
    exact Submodule.add_mem _ (Submodule.mem_sup_left hf) (Submodule.mem_sup_right hg)
  | mul _ _ hf hg =>
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hf))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hg))

theorem span_freeze (x : L → ℝ) : span C q u (freeze x F) ≤ span C q u F := by
  induction F with
  | lit | atom => exact bot_le
  | add _ _ hf hg => exact sup_le_sup hf hg
  | mul _ _ hf hg => exact sup_le (sup_le_sup hf le_rfl) (sup_le_sup le_rfl hg)

theorem local_contact (D : C.Locality) : Contact.Local D.u D.v (contact C q u F) := by
  unfold contact
  induction F with
  | lit => exact Contact.Local.zero _ _
  | atom a => exact D.local_atom q _
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact (hf.smul _).add (hg.smul _)

theorem value_mom :
    C.val q (freeze (C.dirAt q w ∘ u) F) = C.pair (mom C q u F) w := by
  unfold mom val
  induction F with
  | lit => simp [push]
  | atom => rfl
  | add _ _ hf hg =>
    simp only [freeze_add,ev_add,push,map_add,LinearMap.add_apply,hf,hg]
  | mul _ _ hf hg =>
    simp only [freeze_mul,ev_add,ev_mul,push,val,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,hf,hg]
    ring

theorem value_contact :
    C.val q (freeze (C.hessAt q v w ∘ u) F) = C.pair (contact C q u F v) w := by
  unfold contact val
  induction F with
  | lit => simp [push]
  | atom => rfl
  | add _ _ hf hg =>
    simp only [freeze_add,ev_add,push,map_add,LinearMap.add_apply,hf,hg]
  | mul _ _ hf hg =>
    simp only [freeze_mul,ev_add,ev_mul,push,val,map_add,map_smul,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,hf,hg]
    ring

theorem mom_id : mom C q id F = C.grad q F := by
  unfold mom
  induction F with
  | lit | atom => rfl
  | add _ _ hf hg | mul _ _ hf hg => simp only [push,grad,hf,hg]

#print axioms mem_span
#print axioms span_freeze
#print axioms local_contact
#print axioms value_mom
#print axioms value_contact
#print axioms mom_id
end Wheeler.Calculus.Insertion
