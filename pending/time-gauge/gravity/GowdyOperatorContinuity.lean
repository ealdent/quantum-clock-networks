import GowdyOperatorDisplace
import GowdyOperatorMotion

/-!
# Strong continuity of the accumulated mean on its common physical core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Product Physical Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

variable {s a t : ℝ}

theorem motion_packet (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (w : Modes) (N : ℕ)
    (hN : ∀ i ≥ N, w.val i = origin) :
    motion s a t (packet w) = avgMap
      (displacement w N (changeVector s a t).val +
       ∑ i ∈ range N, (contribution s a t w i - displacement w N (contribution s a t rest i))) := by
  rw [motion_eq hs ha ht,Prescription.evaluate_packet,displace_action _ w N hN,
    ←accumulated_onVacuum hs ha ht]
  rfl

theorem motion_packet_continuous (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (w : Modes) :
    ContinuousAt (fun u => motion s a u (packet w)) t := by
  obtain ⟨N,hN⟩ := w.property
  let g (u : ℝ) := avgMap
      (displacement w N (changeVector s a u).val +
       ∑ i ∈ range N, (contribution s a u w i - displacement w N (contribution s a u rest i)))
  have hg : ContinuousAt g t := by
    have hv : ContinuousAt (fun u => (changeVector s a u).val) t :=
      continuous_subtype_val.continuousAt.comp (change_continuous hs ha ht)
    have hd := (displacement w N).continuous
    have hc (i : ℕ) : ContinuousAt (fun u => contribution s a u w i -
        displacement w N (contribution s a u rest i)) t :=
      (contribution_continuous s ha ht w i).sub
        (hd.continuousAt.comp (contribution_continuous s ha ht rest i))
    exact avgMap.continuous.continuousAt.comp ((hd.continuousAt.comp hv).add
      (tendsto_finset_sum (range N) (fun i _ => hc i)))
  apply hg.congr
  filter_upwards [lt_mem_nhds ht] with u hu
  exact (motion_packet hs ha hu w N hN).symm

theorem motion_continuous (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x : test) :
    ContinuousAt (fun u => motion s a u x) t := by
  refine test_induction (P := fun y => ContinuousAt (fun u => motion s a u y) t)
    x (motion_packet_continuous hs ha ht) ?_ ?_ ?_
  · simp only [map_zero,continuousAt_const]
  · intro y z hy hz
    simp only [map_add]
    exact hy.add hz
  · intro c y hy
    simp only [map_smul]
    exact continuousAt_const.smul hy

theorem motion_vacuum (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    motion s a t ⟨Physical.vacuum,test_vacuum⟩ = changeVector s a t := by
  rw [motion_eq hs ha ht]
  exact accumulated_action hs ha ht

theorem motion_symmetric (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    ⟪x.val,motion s a t y⟫_ℂ = ⟪motion s a t x,y.val⟫_ℂ := by
  rw [motion_eq hs ha ht]
  exact (accumulated hs ha ht).physical_symmetric
    (Submodule.inclusion (accumulated hs ha ht).test_le x)
    (Submodule.inclusion (accumulated hs ha ht).test_le y)

#print axioms motion_packet
#print axioms motion_packet_continuous
#print axioms motion_continuous
#print axioms motion_vacuum
#print axioms motion_symmetric
end ADM.Gowdy.Operator
