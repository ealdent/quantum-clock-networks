import SliceLinearGroupBase
import SliceAccuracyBlockBase

/-! # Exact transport of ordered test responses under grouping -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open Sample.Binary (coord cross mixed_normal)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {ι σ : Type} [Fintype ι] {F : ι → Frame} {s : ι → σ} {t : σ → ι}

variable [Fintype σ] [DecidableEq σ]

/-- Grouping changes only the labels and effects, preserving the Hilbert fiber. -/
abbrev groupDevice (D : Device ι) (s : ι → σ) : Device σ where
  H := D.H
  effect := grouped s D.effect
  self := grouped_self D s
  pos := fun u x => (grouped_bounds D s u x).1
  total := grouped_total D s

/-- Both finite sums are regrouped, preserving the operator order. -/
theorem action_grouped (D : Device ι) (s : ι → σ) (r : Row σ) :
    action (groupDevice D s).effect r =
      action D.effect (fun ij => r (s ij.1,s ij.2)) := by
  change (∑ u, ∑ v, (r (u,v) : ℂ) • (grouped s D.effect u * grouped s D.effect v)) =
    ∑ i, ∑ j, (r (s i,s j) : ℂ) • (D.effect i * D.effect j)
  rw [← Finset.sum_fiberwise Finset.univ s (fun i =>
    ∑ j, (r (s i,s j) : ℂ) • (D.effect i * D.effect j))]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [grouped,Finset.sum_mul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_fiberwise Finset.univ s
    (fun j => (r (s i,s j) : ℂ) • (D.effect i * D.effect j))]
  simp only [Finset.mul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]

/-- A single physical probe on representatives has exactly its original
response, for all devices simultaneously. -/
theorem action_ungroup (hL : ∀ i, Label F i = Label F (t (s i)))
    (D : Device ι) (T : Test (representatives F t)) :
    action (groupDevice D s).effect (raw T) = action D.effect (raw (ungroup s T)) := by
  rw [action_grouped]
  apply congrArg (action D.effect)
  funext ij
  exact (raw_ungroup hL T ij.1 ij.2).symm

#print axioms groupDevice
#print axioms action_grouped
#print axioms action_ungroup

end ADM.Slice.Accuracy
