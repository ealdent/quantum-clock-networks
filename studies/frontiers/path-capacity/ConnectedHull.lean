import Frontiers.path_capacity.extensions.SmallerHull

/-! Connected sets in positive dimension need at most d points in a
convex combination in real dimension d. Apply this to vector integrals
on a compact connected parameter set and sort the chosen dates. -/
namespace PathMoments
open Set MeasureTheory Module
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι] {S : Set E}

theorem connected_hull (pos : 0 < finrank ℝ E) (h : IsPreconnected S)
    {x : E} (k : x ∈ convexHull ℝ S) :
    ∃ F : Finset E, ↑F ⊆ S ∧ F.card ≤ finrank ℝ E ∧ x ∈ convexHull ℝ (F : Set E) := by
  classical
  obtain ⟨α,inst,f,p,v,a,b,c,d⟩ := eq_pos_convex_span_of_mem_convexHull k
  have l := a.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rcases l.eq_or_lt with e|e
  · let B : AffineBasis α ℝ E :=
      ⟨f,a,a.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr e⟩
    haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨F,u,w,m⟩ := smaller B (fun i => v (mem_range_self _)) h b c
    refine ⟨F,u,by omega,?_⟩
    rw [← d]
    exact m
  refine ⟨Finset.univ.image f,?_,Finset.card_image_le.trans (by rw [Finset.card_univ];omega),?_⟩
  · simpa only [Finset.coe_image,Finset.coe_univ,image_univ] using v
  rw [← d]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => (b i).le) c
    (fun i m => subset_convexHull ℝ _ (Finset.mem_image_of_mem f m))

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T]
  [OpensMeasurableSpace T] [PreconnectedSpace T] [LinearOrder T]
  (μ : Measure T) [IsProbabilityMeasure μ]

theorem connected_quadrature (pos : 0 < finrank ℝ E) {f : T → E} (hf : Continuous f) :
    ∃ n : ℕ, n+1 ≤ finrank ℝ E ∧ ∃ (t : Fin (n+1) → T) (p : Fin (n+1) → ℝ),
      StrictMono t ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∑ i, p i • f (t i)) = ∫ x, f x ∂μ := by
  classical
  have u : ∀ᵐ x ∂μ, f x ∈ convexHull ℝ (range f) := Filter.Eventually.of_forall
    (fun x => subset_convexHull ℝ _ (mem_range_self x))
  have k := (convex_convexHull ℝ _).integral_mem
    (compact_hull (isCompact_range hf)).isClosed u (sum_exists μ hf)
  obtain ⟨F,r,m,l⟩ := connected_hull pos (isPreconnected_range hf) k
  obtain ⟨n,_,z,p,v,inj,hp,sp,g⟩ := finite_blend l
  have b : n+1 ≤ F.card := by
    have a : Finset.univ.image z ⊆ F := Finset.image_subset_iff.mpr (fun i _ => v i)
    simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card a
  choose q h using (fun i => r (v i))
  have a : Function.Injective q := by
    intro i j e
    exact inj (by rw [← h i,← h j,e])
  obtain ⟨σ,s⟩ := increasing a (Fintype.card_fin _)
  refine ⟨n,b.trans m,q ∘ σ,p ∘ σ,s,fun i => hp _,(σ.sum_comp p).trans sp,?_⟩
  simp only [Function.comp_apply,h]
  exact (σ.sum_comp (fun i => p i • z i)).trans g

end
end PathMoments
