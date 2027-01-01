import GowdyVolumeSpectralLimit

/-! # Borel extension by the π-system of closed lower half-lines

Finite disjoint sums are orthogonal projections. The increasing limit
over all finite subfamilies gives strong countable additivity. Closure
under complements and disjoint countable unions suffices for the Borel
extension. -/

noncomputable section
namespace ADM.Gowdy.VolumeSpectral
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Family

variable {F : Family E} {S T : Set ℝ} {A B : E →L[ℂ] E}

namespace Represents

variable {ι : Type*} {U : ι → Set ℝ} {Q : ι → E →L[ℂ] E}

theorem finite_sum (hq : ∀ i, F.Represents (U i) (Q i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (s : Finset ι) :
    F.Represents (⋃ i ∈ s, U i) (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.empty
  | @insert i s hi ih =>
    have he : Disjoint (U i) (⋃ j ∈ s, U j) := by
      refine disjoint_iUnion₂_right.mpr fun j hj => hd ?_
      exact fun h => hi (h.symm ▸ hj)
    change F.Represents (⋃ j ∈ (↑(insert i s : Finset ι) : Set ι), U j) _
    rw [Finset.coe_insert,Set.biUnion_insert,Finset.sum_insert hi]
    exact (hq i).union ih he

theorem countable_sum [Countable ι] (hq : ∀ i, F.Represents (U i) (Q i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ B : E →L[ℂ] E, F.Represents (⋃ i, U i) B ∧
      ∀ x, HasSum (fun i => Q i x) (B x) := by
  classical
  let u := fun s : Finset ι => ⋃ i ∈ s, U i
  have hm : Monotone u := by
    intro s t hst
    exact iUnion₂_mono' fun i hi => ⟨i,hst hi,Subset.rfl⟩
  have he : (⋃ s, u s) = ⋃ i, U i := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => iUnion₂_subset fun i _ => subset_iUnion U i
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,hi⟩⟩
  have hu : MeasurableSet (⋃ s, u s) := he.symm ▸ MeasurableSet.iUnion fun i => (hq i).measurable
  obtain ⟨B,hb,ht⟩ := increasing (finite_sum hq hd) hm hu
  rw [he] at hb
  refine ⟨B,hb,fun x => ?_⟩
  exact (ht x).congr fun s => ContinuousLinearMap.sum_apply s Q x

end Represents

theorem exists_event (F : Family E) {S : Set ℝ} (hS : MeasurableSet S) :
    ∃ A : E →L[ℂ] E, F.Represents S A := by
  have hg : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
  refine MeasurableSpace.induction_on_inter (C := fun U _ => ∃ A, F.Represents U A)
    hg isPiSystem_Iic ⟨0,F.empty⟩ ?_ ?_ ?_ S hS
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,F.half t⟩
  · rintro _ _ ⟨A,hA⟩
    exact ⟨_,hA.compl⟩
  intro U hd _ he
  choose Q hQ using he
  obtain ⟨B,hB,_⟩ := Represents.countable_sum hQ hd
  exact ⟨B,hB⟩

/-- The unique orthogonal projection with the specified Borel event law. -/
def event (F : Family E) {S : Set ℝ} (hS : MeasurableSet S) : E →L[ℂ] E :=
  Classical.choose (F.exists_event hS)

theorem represents (F : Family E) {S : Set ℝ} (hS : MeasurableSet S) :
    F.Represents S (F.event hS) := Classical.choose_spec (F.exists_event hS)

#print axioms Represents.finite_sum
#print axioms Represents.countable_sum
#print axioms exists_event
#print axioms event
#print axioms represents

end Family
end ADM.Gowdy.VolumeSpectral
