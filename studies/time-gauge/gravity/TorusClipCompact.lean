import TorusAtlas
import Mathlib.Analysis.Normed.Operator.Compact

/-! # Compact weakening of the entire closed box of clipped inputs -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

theorem compact_weaken : IsCompactOperator weaken := by
  apply isCompactOperator_of_tendsto operator_limit
  refine Eventually.of_forall fun S => ?_
  let T := weaken.comp (includeFinite S)
  have hm : IsCompactOperator T := by
    rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
    exact ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds _ zero_lt_one,
      _,(isCompact_closedBall _ _).image T.continuous, Subset.rfl⟩
  exact hm.comp_clm (project S)

def domain (s a : ℝ) : Set State := Metric.closedBall (s,0,0) a

def compactSet (s a : ℝ) : Set State := closure (weaken '' domain s a)

theorem compact (s a : ℝ) : IsCompact (compactSet s a) :=
  compact_weaken.isCompact_closure_image_of_bounded Metric.isBounded_closedBall

theorem mem_compactSet (h : d ∈ domain s a) : weaken d ∈ compactSet s a :=
  subset_closure (mem_image_of_mem _ h)

#print axioms compact_weaken
#print axioms compact

end ADM.Quantum.TorusAtlas.Clip
