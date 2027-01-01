import InvariantVolumeGraphTrial

/-! # Closed sampled relations on the spatial sector

No injectivity of the sampling map is needed. The unclosed graph
is a linear relation even when different inputs agree almost everywhere.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)
  (u : Interaction) (Λ : ℝ)

def spatialRange : Set (Lp ℂ 2 μ) := s.embed '' (spatialKernel : Set Wave)

def spatialGraph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
  (fun p => (s.embed p,s.embed (H u Λ 1 p))) '' (spatialKernel : Set Wave)

theorem spatialGraph_linear :
    s.spatialGraph u Λ =
      (spatialKernel.map (s.embed.prod (s.embed.comp (H u Λ 1))) :
        Set (Lp ℂ 2 μ × Lp ℂ 2 μ)) := rfl

theorem spatialGraph_mem {p : Wave} (hp : p ∈ spatialKernel) :
    (s.embed p,s.embed (H u Λ 1 p)) ∈ s.spatialGraph u Λ := ⟨p,hp,rfl⟩

theorem volume_vertical_of_dense (hd : s.VolumeDense)
    {G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)} (hc : IsClosed G)
    (hv : ∀ p ∈ spatialKernel, (0,s.embed (mult metric.v p)) ∈ G)
    (p : Wave) (hp : p ∈ spatialKernel) : (0,s.embed p) ∈ G := by
  obtain ⟨F,hF,h⟩ := hd p hp
  exact hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds h)
    (Eventually.of_forall fun n => hv (F n) (hF n))

theorem volume_vertical (hb : s.VolumeBound)
    {G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)} (hc : IsClosed G)
    (hv : ∀ p ∈ spatialKernel, (0,s.embed (mult metric.v p)) ∈ G)
    (p : Wave) (hp : p ∈ spatialKernel) : (0,s.embed p) ∈ G :=
  s.volume_vertical_of_dense (s.bounded_volume_dense hb) hc hv p hp

/-- Independent prescription of input and output, first on the polynomial
sector and then by closure. Only the unit-lapse preservation law is needed. -/
theorem closed_relation (hd : s.VolumeDense)
    (G : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ)) (hc : IsClosed (G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)))
    (hg : s.spatialGraph u Λ ⊆ (G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)))
    (hv : ∀ p ∈ spatialKernel, (0,s.embed (mult metric.v p)) ∈ G) :
    closure s.spatialRange ×ˢ closure s.spatialRange ⊆ (G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)) := by
  rw [← closure_prod_eq]
  apply closure_minimal _ hc
  rintro ⟨_,_⟩ ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩
  have h : (0,s.embed (q - H u Λ 1 p)) ∈ G :=
    s.volume_vertical_of_dense hd hc hv _ (spatialKernel.sub_mem hq (H_unit_preserves u Λ hp))
  have e := G.add_mem (hg (s.spatialGraph_mem u Λ hp)) h
  have hq' : s.embed (H u Λ 1 p) + s.embed (q - H u Λ 1 p) = s.embed q := by
    rw [map_sub,add_comm,sub_add_cancel]
  simpa only [Prod.mk_add_mk,add_zero,hq'] using e

theorem closure_spatialGraph_of_dense (hd : s.VolumeDense)
    (hv : ∀ p ∈ spatialKernel,
      (0,s.embed (mult metric.v p)) ∈ closure (s.spatialGraph u Λ)) :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange := by
  apply le_antisymm
  · rw [← closure_prod_eq]
    apply closure_mono
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,⟨_,H_unit_preserves u Λ hp,rfl⟩⟩
  · let G := spatialKernel.map (s.embed.prod (s.embed.comp (H u Λ 1)))
    have he : closure (s.spatialGraph u Λ) = (G.topologicalClosure : Set _) := by
      rw [s.spatialGraph_linear,Submodule.topologicalClosure_coe]
    have hg : s.spatialGraph u Λ ⊆ (G.topologicalClosure : Set _) := by
      rw [← he]
      exact subset_closure
    rw [he] at hv ⊢
    exact s.closed_relation u Λ hd G.topologicalClosure G.isClosed_topologicalClosure hg hv

theorem closure_spatialGraph (hb : s.VolumeBound)
    (hv : ∀ p ∈ spatialKernel,
      (0,s.embed (mult metric.v p)) ∈ closure (s.spatialGraph u Λ)) :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange :=
  s.closure_spatialGraph_of_dense u Λ (s.bounded_volume_dense hb) hv

#print axioms spatialGraph_linear
#print axioms volume_vertical_of_dense
#print axioms volume_vertical
#print axioms closed_relation
#print axioms closure_spatialGraph_of_dense
#print axioms closure_spatialGraph
end ADM.Quantum.HJ.Oscillation.Sampling
