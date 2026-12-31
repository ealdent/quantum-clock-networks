import SliceEventsEntry
import SliceContinuousWeightedProduct

/-! # Uniform bounds for horizontal point measurements, independent of the instrument -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Events
open Pair ContinuousMeter LocalAction.Torus Endpoint.TwoSite
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : V → Readout Ω E} {h : ℝ}
  {x y : X} {A : Surface} {δ : Deck}

open LocalAction (horizontal_period)

omit [CompactSpace Ω] in
theorem band {b : ℝ} (H : SmoothFamily F) (hp : Periodic F δ)
    (ha : horizontal b ∈ EU F δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (b-d) (b+d), horizontal t ∈ EU F δ := by
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff.mp (horizontal_near H hp ha)
  refine ⟨d/2,half_pos hd,fun t ht => hs ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

theorem component_bound {l r : ℝ} (H : SmoothFamily F) (hp : Periodic F spatial)
    (hb : ∀ t ∈ Icc l r, horizontal t ∈ EU F spatial) (v w : X) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc l r, ∀ x, ‖component F t x v w‖ ≤ M := by
  let Z := Ω × ↥(Icc l r) × X
  have hc := along_entry H (fun p : Z => p.1) (fun p => p.2.1.val) (fun p => p.2.2)
    continuous_fst (by fun_prop) (by fun_prop)
    (fun p => (hb _ p.2.1.property).1.2.2 _) v w
  have hk : IsCompact (univ ×ˢ (univ ×ˢ slopeBox) : Set Z) :=
    isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun t ht x => ?_⟩
  apply ContinuousMap.norm_le _ (le_trans zero_le_one (le_max_right _ _)) |>.mpr
  intro ξ
  rw [component_eq H (hb t ht)]
  refine le_trans ?_ (le_max_left _ _)
  refine of_box (P:=fun p => ‖(F ξ).g (t,p) (0,v) (0,w)‖ ≤ K) ?_ ?_ x
  · intro i p
    exact congrArg (fun u : ℝ => ‖u‖ ≤ K) (horizontal_period H hp (hb t ht).1.2.2 ξ v w i p)
  intro y hy
  exact hK (ξ,⟨t,ht⟩,y) ⟨mem_univ _,mem_univ _,hy⟩
#print axioms band
#print axioms component_bound

end Events

end ADM.Slice
