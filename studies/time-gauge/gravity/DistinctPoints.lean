import Contact
import FunctionalJets

/-!
# Removing the contact part is independent of the expression

Finite-order derivatives of local factors give local Hessians.
The remaining Hessian is a sum of rank-one maps. On a nondiscrete
space with a separating multiplier these parts have zero intersection.
Thus any two expressions defining the same function have the same
kinetic term, including after another constraint has acted.
-/
noncomputable section
namespace Wheeler.Calculus
open Poly Contact
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]

private theorem finite_add {S T : V →ₗ[ℝ] P} (hs : FiniteRange S) (ht : FiniteRange T) :
    FiniteRange (S+T) := by
  letI : Module.Finite ℝ (LinearMap.range S) := hs
  letI : Module.Finite ℝ (LinearMap.range T) := ht
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range S ⊔ LinearMap.range T)
  rintro _ ⟨v,rfl⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left (LinearMap.mem_range_self S v))
    (Submodule.mem_sup_right (LinearMap.mem_range_self T v))

private theorem finite_scale {S : V →ₗ[ℝ] P} (hs : FiniteRange S) (c : ℝ) :
    FiniteRange (c • S) := by
  letI : Module.Finite ℝ (LinearMap.range S) := hs
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range S)
  rintro _ ⟨v,rfl⟩
  exact (LinearMap.range S).smul_mem c (LinearMap.mem_range_self S v)

private theorem finite_one (ℓ : V →ₗ[ℝ] ℝ) (p : P) : FiniteRange (ℓ.smulRight p) := by
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ {p})
  rintro _ ⟨v,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private theorem finite_zero : FiniteRange (0 : V →ₗ[ℝ] P) := by
  unfold FiniteRange
  rw [LinearMap.range_zero]
  infer_instance

variable (C : Calculus Q L V P)

theorem finite_mixed (q : Q) (F : Poly L) : FiniteRange (C.mixed q F) := by
  induction F with
  | lit | atom => exact finite_zero
  | add _ _ h j => exact finite_add h j
  | mul _ _ h j =>
    exact finite_add (finite_add (finite_scale h _) (finite_scale j _))
      (finite_add (finite_one _ _) (finite_one _ _))

structure Locality where
  u : Module.End ℝ V
  v : Module.End ℝ P
  nodiscrete : NoModes v
  local_atom : ∀ q a, Local u v (C.hessian q a)

variable {C}

theorem Locality.local_diagonal (D : C.Locality) (q : Q) (F : Poly L) :
    Local D.u D.v (C.diagonal q F) := by
  induction F with
  | lit => exact Local.zero _ _
  | atom a => exact D.local_atom q a
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact (h.smul _).add (j.smul _)

theorem Locality.mixed_eq (D : C.Locality) {F G : Poly L}
    (he : ∀ q, C.val q F = C.val q G) (q : Q) : C.mixed q F = C.mixed q G := by
  have h := C.second_eq he q
  unfold secondMap at h
  have e : C.mixed q F - C.mixed q G = C.diagonal q G - C.diagonal q F := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h, add_comm]
  apply sub_eq_zero.mp
  apply vanish D.nodiscrete (u := D.u)
  · rw [e]
    exact (D.local_diagonal q G).sub (D.local_diagonal q F)
  · rw [sub_eq_add_neg, ← neg_one_smul ℝ (C.mixed q G)]
    exact finite_add (C.finite_mixed q F) (finite_scale (C.finite_mixed q G) _)

theorem Locality.kin_eq (D : C.Locality) {F G : Poly L} {q : Q}
    (he : ∀ y, C.val y F = C.val y G) {N : L → L → L} {A : P →ₗ[ℝ] V}
    (g : C.SymbolAt q N A) :
    C.val q (kin N F) = C.val q (kin N G) := by
  have h := g.kin_trace F
  rw [D.mixed_eq he q] at h
  exact h.unique (g.kin_trace G)

#print axioms finite_mixed
#print axioms Locality.local_diagonal
#print axioms Locality.mixed_eq
#print axioms Locality.kin_eq
end Wheeler.Calculus
