import GraphKinematicsMarker

/-! # Borel recovery without measurable selection of the mark positions -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

namespace Marker
variable {Z Y X : Type} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X]

/-- A family of compact restrictions suffices. In particular no assertion of
continuity of the recovered variable on the entire support is required. -/
theorem factor (K : ℕ → Set Z) (hk : ∀ n, IsCompact (K n))
    (π : Z → Y) (q : Z → X) (hπ : Continuous π) (hq : Continuous q) (x₀ : X)
    (hf : ∀ z ∈ ⋃ n, K n, ∀ w ∈ ⋃ n, K n, π z = π w → q z = q w) :
    ∃ r : Y → X, Measurable r ∧ ∀ z ∈ ⋃ n, K n, r (π z) = q z := by
  classical
  let A := ⋃ n, K n
  let r (y : Y) := if h : y ∈ π '' A then q h.choose else x₀
  have hr (z : Z) (hz : z ∈ A) : r (π z) = q z := by
    have h : π z ∈ π '' A := ⟨z,hz,rfl⟩
    exact (dif_pos h).trans (hf _ h.choose_spec.1 z hz h.choose_spec.2)
  have hm : MeasurableSet (π '' A) := by
    dsimp only [A]
    rw [Set.image_iUnion]
    exact MeasurableSet.iUnion fun n => ((hk n).image hπ).isClosed.measurableSet
  refine ⟨r,measurable_of_isClosed fun S hS => ?_,hr⟩
  have he : r ⁻¹' S = (⋃ n, π '' (K n ∩ (q ⁻¹' S))) ∪
      ((π '' A)ᶜ ∩ {y : Y | x₀ ∈ S}) := by
    ext y
    constructor
    · intro hy
      by_cases h : y ∈ π '' A
      · obtain ⟨z,hz,rfl⟩ := h
        change r (π z) ∈ S at hy
        rw [hr z hz] at hy
        obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hz
        exact Or.inl (Set.mem_iUnion.mpr ⟨n,z,⟨hn,hy⟩,rfl⟩)
      · right
        exact ⟨h,(show r y = x₀ from dif_neg h) ▸ (show r y ∈ S from hy)⟩
    · rintro (hy|hy)
      · obtain ⟨n,z,⟨hz,hz'⟩,rfl⟩ := Set.mem_iUnion.mp hy
        change r (π z) ∈ S
        rw [hr z (Set.mem_iUnion.mpr ⟨n,hz⟩)]
        exact hz'
      · change r y ∈ S
        rw [show r y = x₀ from dif_neg hy.1]
        exact hy.2
  rw [he]
  apply MeasurableSet.union (MeasurableSet.iUnion fun n =>
    (((hk n).inter_right (hS.preimage hq)).image hπ).isClosed.measurableSet)
  exact hm.compl.inter (by by_cases h : x₀ ∈ S <;> simp [h])

end Marker
#print axioms Marker.factor
end ADM.GraphKinematics
