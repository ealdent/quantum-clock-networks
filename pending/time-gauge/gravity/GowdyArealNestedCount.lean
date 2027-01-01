import GowdyArealNestedProjection

/-! # Strong additivity of the inner-coordinate projections

For each finite partial sum the error is the event on the uncovered part
of the union. This avoids interchanging a series and an outer integral. -/

noncomputable section
namespace ADM.Gowdy.ArealNested
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

variable {ι : Type*}

private theorem event_finset_ae {A : ι → Set ℝ} (ha : ∀ i, MeasurableSet (A i))
    (x : Kin (Kin E)) (s : Finset ι) :
    ⇑(∑ i ∈ s, event (ha i) x) =ᵐ[volume] fun ℓ => ∑ i ∈ s, ArealWindow.event (ha i) (x ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero (Kin E) 2 (volume : Measure ℝ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (event (ha i) x) (∑ j ∈ s, event (ha j) x),
      event_ae (ha i) x,ih] with ℓ h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃]

variable [Countable ι]

/-- Countable additivity in the strong operator topology. -/
theorem event_hasSum (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : Kin (Kin E)) :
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
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (event hU x) (∑ i ∈ s, event (ha i) x),event_ae hU x,
      event_finset_ae ha x s,event_ae (hU.diff (hB s)) x] with ℓ h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,h₄]
    apply ext_inner_left ℂ
    intro y
    have hi := L2.integrable_inner (𝕜 := ℂ) y (x ℓ)
    rw [inner_sub_right,inner_sum]
    simp_rw [ArealWindow.event_coefficient]
    rw [integral_diff (hB s) hi.integrableOn (hb s)]
    exact congrArg (fun c => (∫ p in U, ⟪y p,x ℓ p⟫_ℂ) - c)
      (integral_biUnion_finset s (fun i _ => ha i)
        (fun _ _ _ _ h => hd h) (fun _ _ => hi.integrableOn)).symm
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, event (ha i) x) atTop (𝓝 (event hU x))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine (event_vanish (fun s => hU.diff (hB s)) hm he x).congr' ?_
  exact Eventually.of_forall fun s => (congrArg norm (hc s).symm).trans (norm_sub_rev _ _)

theorem event_countable (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x y : Kin (Kin E)) :
    HasSum (fun i => ⟪x,event (ha i) y⟫_ℂ) ⟪x,event (MeasurableSet.iUnion ha) y⟫_ℂ :=
  (event_hasSum A ha hd y).mapL (innerSL ℂ x)

theorem event_countable_sq (A : ι → Set ℝ) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (x : Kin (Kin E)) :
    HasSum (fun i => ‖event (ha i) x‖^2) (‖event (MeasurableSet.iUnion ha) x‖^2) := by
  have he (S : Set ℝ) (hS : MeasurableSet S) :
      (⟪x,event hS x⟫_ℂ).re = ‖event hS x‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),event_inner,event_idem]
    rfl
  simpa only [he] using Complex.hasSum_re (event_countable A ha hd x x)

#print axioms event_hasSum
#print axioms event_countable
#print axioms event_countable_sq

end ADM.Gowdy.ArealNested
