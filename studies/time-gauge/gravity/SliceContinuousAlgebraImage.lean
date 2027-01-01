import SliceContinuousAlgebraBase

/-! # Sharpness on the compact image of a family of readings -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.Readout
open Pair
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

/-- Even if the chosen readings do not distinguish every pair, they determine
a compact image. Every continuous observable constant on its fibers is sharp. -/
theorem sharp_on_fibers {ι : Type} (r : ι → C(Ω,ℝ)) (hr : ∀ i, r i ∈ D.sharp)
    {f : C(Ω,ℝ)} (hf : ∀ x y : Ω, (∀ i, r i x = r i y) → f x = f y) :
    f ∈ D.sharp := by
  let p : Ω → ι → ℝ := fun x i => r i x
  have hc : Continuous p := continuous_pi fun i => (r i).continuous
  let K := Set.range p
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range hc)
  let π : C(Ω,K) := ⟨Set.rangeFactorization p,hc.rangeFactorization⟩
  have hq : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous Set.rangeFactorization_surjective
  have he : Function.FactorsThrough f π := by
    intro x y hxy
    exact hf x y fun i => congrFun (congrArg Subtype.val hxy) i
  let L := ContinuousMap.compRightAlgHom ℝ ℝ π
  let S := D.sharp.comap L
  have hs : S.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
      by_contra! h
      exact hxy (Subtype.ext (funext h))
    let g : C(K,ℝ) := ⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩
    have hg : g ∈ S := hr i
    exact ⟨_,⟨g,hg,rfl⟩,hi⟩
  have hS : IsClosed (S : Set C(K,ℝ)) :=
    D.sharp_closed.preimage (ContinuousMap.compRightAlgHom_continuous ℝ ℝ π)
  have ht : S = ⊤ :=
    (show S.topologicalClosure = S from SetLike.ext' hS.closure_eq).symm.trans
      (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints S hs)
  have hm : hq.lift f he ∈ S := by rw [ht]; exact Algebra.mem_top
  change (hq.lift f he).comp π ∈ D.sharp at hm
  rwa [hq.lift_comp] at hm

/-- Intrinsic description of the sharp algebra by its equivalence classes. -/
theorem sharp_iff_indistinguishable {f : C(Ω,ℝ)} :
    f ∈ D.sharp ↔
      ∀ x y : Ω, (∀ g : C(Ω,ℝ), g ∈ D.sharp → g x = g y) → f x = f y := by
  refine ⟨fun h _ _ he => he f h,fun h => ?_⟩
  exact D.sharp_on_fibers (fun g : D.sharp => g.val) (fun g => g.property)
    (fun x y he => h x y fun g hg => he ⟨g,hg⟩)

#print axioms sharp_on_fibers
#print axioms sharp_iff_indistinguishable

end ADM.Slice.ContinuousMeter.Readout
