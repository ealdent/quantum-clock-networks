import JetWardSpatial

/-!
# The localized nested normal test on its own invariant span

No representatives of negative weight are added to the domain. It suffices
to test spatial symmetry between images of one Lie tree on the seed,
as the lapse profiles vary.
-/
noncomputable section
namespace ADM.Quantum.JetWard
open TorusSpace Wheeler HJ Half
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1200000

variable {ι : Type} [DecidableEq ι] [Fintype ι] {u : Interaction} {Λ : ℝ} {P : Ops ι}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem LieFamily.null (h : LieFamily u Λ Finset.univ P) (hι : 3 ≤ Fintype.card ι)
    (J : Wave →ₗ[ℂ] E)
    (hs : ∀ t, Trig t → ∀ f g, ⟪J (shift t (state P f)),J (state P g)⟫_ℂ =
      ⟪J (state P f),J (shift t (state P g))⟫_ℂ)
    (f : ι → R) : J (state P f) = 0 := by
  obtain ⟨o⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk⟩ := h.bound o
  apply half_symmetric o (asFamily h.connected.seed) J hι hk _ f
  intro t ht a b
  have e := hs t ht a b
  rw [h.on_full,h.on_full] at e
  exact e

theorem LieFamily.null_on (h : LieFamily u Λ Finset.univ P) (hι : 3 ≤ Fintype.card ι)
    {W : Submodule ℂ Wave} (hm : ∀ f, state P f ∈ W)
    (J : Wave →ₗ[ℂ] E) (hs : ∀ X, DensityCov.SymmetricOn W J (D X))
    (f : ι → R) : J (state P f) = 0 :=
  h.null hι J (fun _ _ a b => hs _ (hm a) (hm b)) f

def treeSpan (P : Ops ι) : Submodule ℂ Wave :=
  Submodule.span ℂ (Set.range (state P))

omit [DecidableEq ι] [Fintype ι] in
theorem tree_mem (P : Ops ι) (f : ι → R) : state P f ∈ treeSpan P :=
  Submodule.subset_span ⟨f,rfl⟩

theorem LieFamily.shift_state (h : LieFamily u Λ Finset.univ P) {W : Submodule ℂ Wave}
    (hm : ∀ f, state P f ∈ W) (t : R) (f : ι → R) :
    shift t (state P f) ∈ W := by
  rw [h.on_seed]
  exact W.smul_mem _ (W.sum_mem (fun _ _ => hm _))

theorem LieFamily.null_restricted (h : LieFamily u Λ Finset.univ P) (hι : 3 ≤ Fintype.card ι)
    {W : Submodule ℂ Wave} (hm : ∀ f, state P f ∈ W)
    (J : W →ₗ[ℂ] E)
    (hs : ∀ t, Trig t → ∀ f g,
      ⟪J ⟨_,h.shift_state hm t f⟩,J ⟨_,hm g⟩⟫_ℂ =
      ⟪J ⟨_,hm f⟩,J ⟨_,h.shift_state hm t g⟩⟫_ℂ)
    (f : ι → R) : J ⟨_,hm f⟩ = 0 := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (p : W) : K p.val = J p := LinearMap.congr_fun hK p
  rw [← e]
  apply h.null hι K _ f
  intro t ht a b
  simpa only [← e] using hs t ht a b

theorem LieFamily.span_zero (h : LieFamily u Λ Finset.univ P) (hι : 3 ≤ Fintype.card ι)
    (J : treeSpan P →ₗ[ℂ] E)
    (hs : ∀ t, Trig t → ∀ f g,
      ⟪J ⟨_,h.shift_state (tree_mem P) t f⟩,J ⟨_,tree_mem P g⟩⟫_ℂ =
      ⟪J ⟨_,tree_mem P f⟩,J ⟨_,h.shift_state (tree_mem P) t g⟩⟫_ℂ) :
    J = 0 := by
  obtain ⟨K,hK⟩ := J.exists_extend
  have e (p : treeSpan P) : K p.val = J p := LinearMap.congr_fun hK p
  have he : treeSpan P ≤ LinearMap.ker K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact LinearMap.mem_ker.mpr ((e ⟨_,tree_mem P f⟩).trans
      (h.null_restricted hι (tree_mem P) J hs f))
  apply LinearMap.ext
  intro p
  rw [← e]
  exact LinearMap.mem_ker.mp (he p.property)

#print axioms LieFamily.null
#print axioms LieFamily.null_on
#print axioms LieFamily.null_restricted
#print axioms LieFamily.span_zero
end ADM.Quantum.JetWard
