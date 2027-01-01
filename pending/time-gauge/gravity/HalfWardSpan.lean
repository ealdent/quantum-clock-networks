import HalfWard

/-! # No spatially symmetric positive realization of the defect subspace

The defect span is invariant under the spatial generators. It therefore
makes sense to pose this question entirely on that space, with no
domain for the individual normal operators.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1100000

variable (u : Interaction) (Λ : ℝ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def defectSpan : Submodule ℂ Wave :=
  Submodule.span ℂ {p | ∃ f k h, p = defect u Λ f k h}

theorem in_defectSpan (f k h : R) : defect u Λ f k h ∈ defectSpan u Λ :=
  Submodule.subset_span ⟨f,k,h,rfl⟩

theorem D_defectSpan (X : Vec R) : ∀ p ∈ defectSpan u Λ, D X p ∈ defectSpan u Λ := by
  intro p hp
  unfold defectSpan at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f,k,h,rfl⟩ := hp
    rw [D_defect]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.add_mem _ (in_defectSpan u Λ _ _ _) (in_defectSpan u Λ _ _ _))
      (in_defectSpan u Λ _ _ _))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a p _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

def defectShift (X : Vec R) : Module.End ℂ (defectSpan u Λ) :=
  (D X).restrict (D_defectSpan u Λ X)

theorem span_in_kernel (J : Wave →ₗ[ℂ] E)
    (hd : ∀ X, DensityCov.SymmetricOn (defectSpan u Λ) J (D X)) :
    defectSpan u Λ ≤ LinearMap.ker J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,k,h,rfl⟩
  exact defect_null u Λ (in_defectSpan u Λ) J hd f k h

/-- This version needs only matrix elements between individual defects,
without an ambient core hypothesis. -/
theorem defect_pairs (J : Wave →ₗ[ℂ] E)
    (hd : ∀ X a b h c d k, ⟪J (D X (defect u Λ a b h)),J (defect u Λ c d k)⟫_ℂ =
      ⟪J (defect u Λ a b h),J (D X (defect u Λ c d k))⟫_ℂ) :
    defectSpan u Λ ≤ LinearMap.ker J := by
  apply span_in_kernel
  intro X p q hp hq
  unfold defectSpan at hp hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,b,h,rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq => obtain ⟨c,d,k,rfl⟩ := hq; exact hd X a b h c d k
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,map_add,inner_add_right,inner_add_right,hx,hy]
    | smul c x _ hx => rw [map_smul,map_smul,map_smul,inner_smul_right,inner_smul_right,hx]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,inner_add_left,inner_add_left,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,hx]

/-- A realization defined only on the invariant span must itself be zero.
An algebraic extension is used during the proof. Its off-domain values
enter none of the required symmetry equations. -/
theorem only_zero_on_defects (J : (defectSpan u Λ) →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (defectShift u Λ X p),J q⟫_ℂ = ⟪J p,J (defectShift u Λ X q)⟫_ℂ) :
    J = 0 := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (p : defectSpan u Λ) : K p.val = J p := LinearMap.congr_fun hK p
  have hs (X) : DensityCov.SymmetricOn (defectSpan u Λ) K (D X) := by
    intro p q hp hq
    have he := hd X ⟨p,hp⟩ ⟨q,hq⟩
    simp only [← e] at he
    exact he
  apply LinearMap.ext
  intro p
  rw [← e]
  exact span_in_kernel u Λ K hs p.property

#print axioms D_defectSpan
#print axioms defect_pairs
#print axioms only_zero_on_defects
end ADM.Quantum.Half
