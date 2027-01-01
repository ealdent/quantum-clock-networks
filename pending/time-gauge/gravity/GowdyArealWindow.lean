import GowdyArealWindowTail
import GowdyArealWindowShift

/-! # Countable additivity of the position projections

For a disjoint family, the error after any finite partial sum is the
projection onto the uncounted part of the union. Those remainders
decrease to the empty set, so convergence holds in norm on every vector. -/

noncomputable section
namespace ADM.Gowdy.ArealWindow
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 210000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

variable {ι : Type*} [Countable ι]

theorem event_countable (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x y : Kin E) :
    HasSum (fun i => ⟪x,event (ha i) y⟫_ℂ) ⟪x,event (MeasurableSet.iUnion ha) y⟫_ℂ := by
  simp_rw [event_coefficient]
  exact hasSum_integral_iUnion ha hd
    (L2.integrable_inner (𝕜 := ℂ) x y).integrableOn

theorem event_countable_sq (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : Kin E) :
    HasSum (fun i => ‖event (ha i) x‖^2) (‖event (MeasurableSet.iUnion ha) x‖^2) := by
  simp_rw [event_norm_sq]
  exact hasSum_integral_iUnion ha hd
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)).integrableOn

/-- Countable additivity in the strong operator topology. -/
theorem event_hasSum (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : Kin E) :
    HasSum (fun i => event (ha i) x) (event (MeasurableSet.iUnion ha) x) := by
  classical
  let U := ⋃ i, A i
  let B (s : Finset ι) := ⋃ i ∈ s, A i
  have hU : MeasurableSet U := MeasurableSet.iUnion ha
  have hB (s : Finset ι) : MeasurableSet (B s) := s.measurableSet_biUnion (fun i _ => ha i)
  have hb (s : Finset ι) : B s ⊆ U := iUnion₂_subset (fun i _ => subset_iUnion A i)
  have hm : Antitone (fun s => U \ B s) := by
    intro s t h
    exact diff_subset_diff_right (iUnion₂_subset (fun i hi =>
      subset_iUnion₂ (s := fun j _ => A j) i (h hi)))
  have he : (⋂ s : Finset ι, U \ B s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hp ∅).1
    exact (mem_iInter.mp hp {i}).2 (mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,hi⟩)
  have hc (s : Finset ι) :
      event hU x - (∑ i ∈ s, event (ha i) x) = event (hU.diff (hB s)) x := by
    apply ext_inner_left ℂ
    intro y
    have hi := L2.integrable_inner (𝕜 := ℂ) y x
    rw [inner_sub_right,inner_sum]
    simp_rw [event_coefficient]
    rw [integral_diff (hB s) hi.integrableOn (hb s)]
    exact congrArg (fun c => (∫ p in U, ⟪y p,x p⟫_ℂ) - c)
      (integral_biUnion_finset s (fun i _ => ha i)
        (fun _ _ _ _ h => hd h) (fun _ _ => hi.integrableOn)).symm
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, event (ha i) x) atTop (𝓝 (event hU x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (event_vanish (fun s => hU.diff (hB s)) hm he x).congr' ?_
  exact Eventually.of_forall fun s => (congrArg norm (hc s).symm).trans (norm_sub_rev _ _)

#print axioms event_countable
#print axioms event_countable_sq
#print axioms event_hasSum

end ADM.Gowdy.ArealWindow
