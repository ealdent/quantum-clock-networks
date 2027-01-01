import Overlap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/- Linked readings are not only enough. Without them the history is not fixed. -/
namespace Needed
open Overlap TensorProduct

variable {𝕜 R C S : Type*} [RCLike 𝕜] [NormedAddCommGroup C] [InnerProductSpace 𝕜 C] [FiniteDimensional 𝕜 C] [AddCommGroup S] [Module 𝕜 S]

/-- A clock with the states `c r`, which is asked in the usual way. -/
noncomputable def clock (c : R → C) (nz : ∀ r, c r ≠ 0) : Dial 𝕜 R (C ⊗[𝕜] S) S := usual c (fun r => (innerSL 𝕜 (c r)).toLinearMap) fun r => by simpa using nz r

/-- **Two readings that are not linked can be treated in any two ways.** For every map `U` of the rest there is a change of description that keeps every reading, does `U` at `r₀` and nothing at `r₁`.
    If `U` can be undone, so can the change of description. -/
theorem free (c : R → C) (nz : ∀ r, c r ≠ 0) {r₀ r₁ : R} (no : ¬ (clock (𝕜 := 𝕜) (S := S) c nz).Linked r₀ r₁) (U : S →ₗ[𝕜] S) :
    ∃ W, (clock (𝕜 := 𝕜) (S := S) c nz).Keeps W ∧ (clock (𝕜 := 𝕜) (S := S) c nz).at W r₀ = U ∧ (clock (𝕜 := 𝕜) (S := S) c nz).at W r₁ = LinearMap.id ∧
      ∀ U', U' ∘ₗ U = LinearMap.id → ∃ W', W' ∘ₗ W = LinearMap.id := by
  classical
  let D := clock (𝕜 := 𝕜) (S := S) c nz
  have ov : ∀ r r', D.ov r r' = inner 𝕜 (c r) (c r') := fun r r' => rfl
  let A : Set R := {r | D.Linked r₀ r}
  let K : Submodule 𝕜 C := Submodule.span 𝕜 (c '' A)
  let P : C →ₗ[𝕜] C := K.starProjection.toLinearMap
  have inA : ∀ r ∈ A, P (c r) = c r := fun r h => Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨r, h, rfl⟩)
  have outA : ∀ r ∉ A, P (c r) = 0 := fun r h => by
    refine (Submodule.starProjection_apply_eq_zero_iff K).mpr ?_
    rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      by_contra o
      exact h (Relation.ReflTransGen.tail hs o)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have adj : ∀ r x, inner 𝕜 (c r) (P x) = inner 𝕜 (P (c r)) x := fun r x => (Submodule.inner_starProjection_left_eq_right K _ _).symm
  let W : C ⊗[𝕜] S →ₗ[𝕜] C ⊗[𝕜] S := TensorProduct.map P U + TensorProduct.map (LinearMap.id - P) LinearMap.id
  have get_t : ∀ r x s, D.get r (x ⊗ₜ[𝕜] s) = (inner 𝕜 (c r) x : 𝕜) • s := fun r x s => by simp [D, clock, usual]
  have put_t : ∀ r s, D.put r s = c r ⊗ₜ[𝕜] s := fun r s => rfl
  have Win : ∀ r ∈ A, ∀ s, W (c r ⊗ₜ s) = c r ⊗ₜ U s := fun r h s => by simp [W, inA r h]
  have Wout : ∀ r ∉ A, ∀ s, W (c r ⊗ₜ s) = c r ⊗ₜ s := fun r h s => by simp [W, outA r h]
  have keeps : D.Keeps W := fun r Ψ => by
    induction Ψ with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x s =>
      simp only [Dial.reads, LinearMap.comp_apply, get_t, put_t]
      by_cases h : r ∈ A
      · rw [Win r h]
        simp [W, get_t, adj, inA r h, inner_sub_right]
      · rw [Wout r h]
        simp [W, get_t, adj, outA r h, inner_sub_right]
  have nz' : ∀ r, (inner 𝕜 (c r) (c r) : 𝕜) ≠ 0 := D.real
  have PP : ∀ x, P (P x) = P x := fun x => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K x)
  refine ⟨W, keeps, ?_, ?_, fun U' h => ⟨TensorProduct.map P U' + TensorProduct.map (LinearMap.id - P) LinearMap.id, TensorProduct.ext' fun x s => ?_⟩⟩
  · ext s
    have h : r₀ ∈ A := Relation.ReflTransGen.refl
    change (D.ov r₀ r₀)⁻¹ • D.get r₀ (W (c r₀ ⊗ₜ s)) = U s
    rw [Win r₀ h, get_t, ov, smul_smul, inv_mul_cancel₀ (nz' r₀), one_smul]
  · ext s
    change (D.ov r₁ r₁)⁻¹ • D.get r₁ (W (c r₁ ⊗ₜ s)) = s
    rw [Wout r₁ no, get_t, ov, smul_smul, inv_mul_cancel₀ (nz' r₁), one_smul]
  · have h' : U' (U s) = s := LinearMap.congr_fun h s
    simp [W, PP, h', ← TensorProduct.add_tmul]

/-- **Exactly.** The readings of a clock fix the history of the rest if and only if chains of overlapping readings lead from every reading to every other. -/
theorem exactly [Nontrivial S] (c : R → C) (nz : ∀ r, c r ≠ 0) :
    (∀ W, (clock (𝕜 := 𝕜) (S := S) c nz).Keeps W → ∀ r r', (clock (𝕜 := 𝕜) (S := S) c nz).at W r = (clock (𝕜 := 𝕜) (S := S) c nz).at W r') ↔ ∀ r r', (clock (𝕜 := 𝕜) (S := S) c nz).Linked r r' := by
  constructor
  · intro h r r'
    by_contra no
    obtain ⟨W, k, a, b, -⟩ := free c nz no (0 : S →ₗ[𝕜] S)
    have := h W k r r'
    rw [a, b] at this
    obtain ⟨u, hu⟩ := exists_ne (0 : S)
    exact hu (by simpa using (LinearMap.congr_fun this u).symm)
  · exact fun all W k r r' => linked_alike k (all r r')

#print axioms free
#print axioms exactly
end Needed
