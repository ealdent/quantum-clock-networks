import GowdyVolumeFlowCone
import GowdyArealWindowTail

/-! # Both sides of a moving volume threshold -/
noncomputable section
namespace ADM.Gowdy.VolumeFlow
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealWindow Set
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped ComplexConjugate
variable {c t : ℝ} {f : ℝ → Kin E} {u v x z : Kin E} {P C : E →L[ℂ] E}

def right (c : ℝ) : Kin E →L[ℂ] Kin E := event (measurableSet_Ioi (a := c))

theorem partition (c : ℝ) (x : Kin E) : ‖left c x‖^2 + ‖right c x‖^2 = ‖x‖^2 := by
  have h := measure_add_measure_compl (μ := law x) (measurableSet_Iic (a := c))
  rw [compl_Iic,law_apply measurableSet_Iic,law_apply measurableSet_Ioi,law_univ,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h

theorem left_tail (c : ℝ) (x : Kin E) :
    Tendsto (fun b : ℝ => ‖left (c-3/4*b) x‖) atTop (𝓝 0) := by
  refine event_vanish (A := fun i : ℝ => Iic (c-3/4*i)) (fun _ => measurableSet_Iic)
    (fun _ _ h => Iic_subset_Iic.mpr (by linarith)) ?_ x
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h : p ≤ c-3/4*(4/3*(c-p+1)) := mem_iInter.mp hp (4/3*(c-p+1))
  linarith

theorem right_tail (c : ℝ) (x : Kin E) :
    Tendsto (fun b : ℝ => ‖right (c+3/4*b) x‖) atTop (𝓝 0) := by
  refine event_vanish (A := fun i : ℝ => Ioi (c+3/4*i)) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi (by linarith)) ?_ x
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have h : c+3/4*(4/3*(p-c)) < p := mem_iInter.mp hp (4/3*(p-c))
  linarith

#print axioms partition
#print axioms left_tail
#print axioms right_tail

end ADM.Gowdy.VolumeFlow
