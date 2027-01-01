import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! # Transferring contraction estimates from overlapping invariant ranges

The squared norms of a self-adjoint orbit form a convex sequence. Bounded
orbits in the algebraic span therefore suffice, even if their bounds depend
on the chosen decompositions of the input vectors.
-/
noncomputable section
namespace ADM.Quantum.Sharp
open Set
open scoped InnerProductSpace
set_option maxHeartbeats 540000

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem orbit_convex (A : E →L[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    ‖A x‖^2 - ‖x‖^2 ≤ ‖A (A x)‖^2 - ‖A x‖^2 := by
  have he : ⟪A x,A x⟫_ℂ = ⟪x,A (A x)⟫_ℂ := hA.isSymmetric _ _
  have hn := sq_nonneg ‖x - A (A x)‖
  rw [norm_sub_sq (𝕜 := ℂ),← he,inner_self_eq_norm_sq] at hn
  linarith only [hn]

theorem contract_of_bounded_orbit (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (x : E) (hb : ∃ C : ℝ, ∀ n : ℕ, ‖(A^n) x‖ ≤ C) : ‖A x‖ ≤ ‖x‖ := by
  obtain ⟨C,hC⟩ := hb
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  by_contra! hh
  let δ := ‖A x‖^2 - ‖x‖^2
  have hp : 0 < δ := sub_pos.mpr hh
  have grow (n : ℕ) : ‖x‖^2 + (n:ℝ)*δ ≤ ‖(A^n) x‖^2 ∧
      δ ≤ ‖A ((A^n) x)‖^2 - ‖(A^n) x‖^2 := by
    induction n with
    | zero => simp [δ]
    | succ n ih =>
      rw [pow_succ' A n,ContinuousLinearMap.mul_apply]
      refine ⟨?_,ih.2.trans (orbit_convex A hA _)⟩
      push_cast
      linarith only [ih.1,ih.2]
  obtain ⟨n,hn⟩ := exists_nat_gt ((C^2 - ‖x‖^2)/δ)
  have hn' := pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
  linarith only [(div_lt_iff₀ hp).mp hn,(grow n).1,hn']

/-- A self-adjoint operator contracting each of a total family of invariant
ranges is a contraction. The ranges need not be orthogonal or independent. -/
theorem contract_of_fibers (V : ι → F →ₗᵢ[ℂ] E)
    (hd : Dense ((Submodule.span ℂ (⋃ i, Set.range (V i))) : Set E))
    (A : E →L[ℂ] E) (hA : IsSelfAdjoint A)
    (hi : ∀ i x, A (V i x) ∈ Set.range (V i))
    (h : ∀ i x, ‖A (V i x)‖ ≤ ‖V i x‖) (x : E) : ‖A x‖ ≤ ‖x‖ := by
  refine hd.induction (P := fun y => ‖A y‖ ≤ ‖y‖) ?_
    (isClosed_le A.continuous.norm continuous_norm) x
  intro y hy
  apply contract_of_bounded_orbit A hA
  change y ∈ Submodule.span ℂ (⋃ i, Set.range (V i)) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hy
    clear hy
    obtain ⟨u,rfl⟩ := hi'
    refine ⟨‖V i u‖, fun n => ?_⟩
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      obtain ⟨v,hv⟩ := hi i u
      rw [pow_succ,ContinuousLinearMap.mul_apply,← hv]
      exact (ih v).trans (by rw [hv]; exact h i u)
  | zero => exact ⟨0, fun n => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C,hC⟩ := hx
    obtain ⟨D,hD⟩ := hy
    exact ⟨C+D, fun n => by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  | smul a x _ hx =>
    obtain ⟨C,hC⟩ := hx
    exact ⟨‖a‖ * C, fun n => by
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)⟩

#print axioms contract_of_bounded_orbit
#print axioms contract_of_fibers

end ADM.Quantum.Sharp
