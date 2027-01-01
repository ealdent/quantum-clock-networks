import GowdyVolumeUVDenseSpan

/-! # Extending a Gram-preserving relabeling

The closed linear span of the graph carries two isometric projections.
Each projection has closed range and contains every squeezed vector.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

theorem ray_induction (P : Oscillator → Prop) (hc : IsClosed {x | P x})
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x+y))
    (hsmul : ∀ c : ℂ, ∀ x, P x → P (c • x)) (h : ∀ z, P (ray z)) (x : Oscillator) :
    P x := by
  refine closure_minimal ?_ hc (ray_dense x)
  intro y hy
  change P y
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨z,rfl⟩ := hy; exact h z
  | zero => exact h0
  | add u v _ _ hu hv => exact hadd u v hu hv
  | smul c u _ hu => exact hsmul c u hu

theorem ray_ext {A B : Product.Op Oscillator} (h : ∀ z, A (ray z) = B (ray z)) :
    A = B := by
  apply LinearIsometryEquiv.ext
  refine ray_induction (fun x => A x = B x) (isClosed_eq A.continuous B.continuous)
    (by simp) (fun x y hx hy => ?_) (fun c x hx => ?_) h
  · dsimp only at hx hy ⊢
    rw [map_add, map_add, hx, hy]
  · dsimp only at hx ⊢
    rw [map_smul, map_smul, hx]

private theorem surjective_of_ray {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →ₗᵢ[ℂ] Oscillator)
    (h : ∀ z, ∃ x, T x = ray z) : Function.Surjective T := by
  intro x
  refine ray_induction (fun y => y ∈ Set.range T) T.isometry.isClosedEmbedding.isClosed_range
    ⟨0,map_zero T⟩ ?_ ?_ h x
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v, map_add T u v⟩
  · rintro c _ ⟨u,rfl⟩
    exact ⟨c • u, map_smul T c u⟩

private theorem gram_norm (L : Labels ≃ Labels)
    (h : ∀ z w, ⟪ray (L z), ray (L w)⟫_ℂ = ⟪ray z, ray w⟫_ℂ)
    (x : Labels →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ ray x‖ =
      ‖Finsupp.linearCombination ℂ (fun z => ray (L z)) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

theorem ray_unitary (L : Labels ≃ Labels)
    (h : ∀ z w, ⟪ray (L z), ray (L w)⟫_ℂ = ⟪ray z, ray w⟫_ℂ) :
    ∃ A : Product.Op Oscillator, ∀ z, A (ray z) = ray (L z) := by
  let R := fun z => ray (L z)
  let G := LinearMap.range
    ((Finsupp.linearCombination ℂ ray).prod (Finsupp.linearCombination ℂ R))
  have hn : (G.topologicalClosure : Set (Oscillator × Oscillator)) ⊆
      {z | ‖z.1‖ = ‖z.2‖} := by
    refine closure_minimal ?_ (isClosed_eq continuous_fst.norm continuous_snd.norm)
    rintro _ ⟨x,rfl⟩
    exact gram_norm L h x
  have hg (z : Labels) : (ray z, R z) ∈ G.topologicalClosure := by
    apply G.le_topologicalClosure
    refine ⟨Finsupp.single z 1, ?_⟩
    change (Finsupp.linearCombination ℂ ray (Finsupp.single z 1),
      Finsupp.linearCombination ℂ R (Finsupp.single z 1)) = _
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul]
  let P : G.topologicalClosure →ₗᵢ[ℂ] Oscillator :=
    ⟨(LinearMap.fst ℂ _ _).comp G.topologicalClosure.subtype, fun z => by
      change ‖z.val.1‖ = ‖z.val‖
      rw [Prod.norm_def, show ‖z.val.1‖ = ‖z.val.2‖ from hn z.property, max_self]⟩
  let Q : G.topologicalClosure →ₗᵢ[ℂ] Oscillator :=
    ⟨(LinearMap.snd ℂ _ _).comp G.topologicalClosure.subtype, fun z => by
      change ‖z.val.2‖ = ‖z.val‖
      rw [Prod.norm_def, show ‖z.val.1‖ = ‖z.val.2‖ from hn z.property, max_self]⟩
  have hp := surjective_of_ray P fun z => ⟨⟨_,hg z⟩, rfl⟩
  have hq : Function.Surjective Q := by
    apply surjective_of_ray
    intro w
    obtain ⟨z,rfl⟩ := L.surjective w
    exact ⟨⟨_,hg z⟩,rfl⟩
  let U := LinearIsometryEquiv.ofSurjective P hp
  let V := LinearIsometryEquiv.ofSurjective Q hq
  refine ⟨U.symm.trans V, fun z => ?_⟩
  let y : G.topologicalClosure := ⟨_,hg z⟩
  change V (U.symm (U y)) = V y
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem ray_unitary_unique (L : Labels ≃ Labels)
    (h : ∀ z w, ⟪ray (L z), ray (L w)⟫_ℂ = ⟪ray z, ray w⟫_ℂ) :
    ∃! A : Product.Op Oscillator, ∀ z, A (ray z) = ray (L z) := by
  obtain ⟨A,hA⟩ := ray_unitary L h
  exact ⟨A, hA, fun B hB => ray_ext fun z => (hB z).trans (hA z).symm⟩

#print axioms ray_induction
#print axioms ray_ext
#print axioms ray_unitary
#print axioms ray_unitary_unique

end ADM.Gowdy.VolumeUV
