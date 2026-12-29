import DustCyclicity

/-!
# Density of the linear span of the constant state's orbit

The wave at a single time and its subsequent translates generate
the whole Hilbert space by superposition and limits.
-/

noncomputable section
namespace DustEnergy.Band
open Set

private theorem orbit_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (u : ℝ → V →L[ℂ] V) (v : V) (h0 : u 0 = 1) (hadd : ∀ t s, u (t+s) = u t * u s)
    (h : ∀ K : Submodule ℂ V, IsClosed (K : Set V) → v ∈ K →
      (∀ t f, f ∈ K → u t f ∈ K) → K = ⊤) :
    (Submodule.span ℂ (range (fun t : ℝ => u t v))).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (range (fun t : ℝ => u t v))
  apply h K.topologicalClosure K.isClosed_topologicalClosure
  · exact K.le_topologicalClosure (Submodule.subset_span
      ⟨0, by simp only [h0, ContinuousLinearMap.one_apply]⟩)
  intro t f hf
  have sub : K ≤ K.topologicalClosure.comap (u t).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s,rfl⟩
    change u t (u s v) ∈ K.topologicalClosure
    exact K.le_topologicalClosure (Submodule.subset_span
      ⟨t+s, by simp only [hadd, ContinuousLinearMap.mul_apply]⟩)
  exact K.topologicalClosure_minimal sub
    (K.isClosed_topologicalClosure.preimage (u t).continuous) hf

theorem orbit_dense (B : Band) :
    (Submodule.span ℂ (range (fun t : ℝ => B.evolve t B.seed))).topologicalClosure = ⊤ :=
  orbit_span B.evolve B.seed B.evolve_zero B.evolve_add B.cyclic

#print axioms orbit_dense
end DustEnergy.Band
