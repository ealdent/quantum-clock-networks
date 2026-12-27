import Frontiers.path_capacity.extensions.CompactHull

/-! Exact positive quadrature on a compact parameter space with ordered
labels. The nodes can be chosen in strict increasing order. -/
namespace PathMoments
open Set MeasureTheory Module
noncomputable section

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]

theorem sum_exists {E : Type} [NormedAddCommGroup E] {f : T → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [LinearOrder T] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem increasing {ι U : Type} [Fintype ι] [LinearOrder U] {q : ι → U}
    (a : Function.Injective q) {m : ℕ} (b : Fintype.card ι = m) :
    ∃ σ : Fin m ≃ ι, StrictMono (q ∘ σ) := by
  letI : LinearOrder ι := LinearOrder.lift' q a
  let σ := Fintype.orderIsoFinOfCardEq ι b
  exact ⟨σ.toEquiv,fun _ _ u => σ.strictMono u⟩

theorem quadrature {f : T → E} (hf : Continuous f) :
    ∃ n : ℕ, n+1 ≤ finrank ℝ E + 1 ∧ ∃ (t : Fin (n+1) → T) (p : Fin (n+1) → ℝ),
      StrictMono t ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • f (t i)) = ∫ x, f x ∂μ := by
  have u : ∀ᵐ x ∂μ, f x ∈ convexHull ℝ (range f) := Filter.Eventually.of_forall
    (fun x => subset_convexHull ℝ _ (mem_range_self x))
  have k := (convex_convexHull ℝ _).integral_mem
    (compact_hull (isCompact_range hf)).isClosed u (sum_exists μ hf)
  obtain ⟨n,b,z,p,v,inj,hp,sp,g⟩ := finite_blend k
  choose q h using v
  have a : Function.Injective q := by
    intro i j e
    exact inj (by rw [← h i,← h j,e])
  obtain ⟨σ,s⟩ := increasing a (Fintype.card_fin _)
  refine ⟨n,b,q ∘ σ,p ∘ σ,s,fun i => hp _,(σ.sum_comp p).trans sp,?_⟩
  simp only [Function.comp_apply,h]
  exact (σ.sum_comp (fun i => p i • z i)).trans g

end
end PathMoments
