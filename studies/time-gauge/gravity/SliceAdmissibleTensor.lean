import SliceAdmissiblePeriod

/-! # Recovering a positive-trace periodic tensor on each horizontal slice -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Lorentz Torus
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {t : ℝ}
  (H : SmoothFamily F) (hp : Periodic F spatial) (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)
open TorusSpace Quantum.TorusAtlas.Homogeneous

def spatialTensor (ξ : Ω) : Tensor R := fun i j =>
  ⟨fun x => (F ξ).g (t,x) (0,axis i) (0,axis j),
    horizontal_smooth_entry hc ξ _ _, horizontal_period H hp hc ξ _ _⟩

theorem tensor_entry (ξ : Ω) (x : X) (i j : I) :
    eval x (spatialTensor H hp hc ξ i j) = (F ξ).g (t,x) (0,axis i) (0,axis j) := rfl

theorem tensor_trace (ξ : Ω) : 0 < scaleSquared (spatialTensor H hp hc ξ) := by
  refine div_pos (avg_pos _ (fun x => ?_)) (by norm_num)
  rw [pair_delta,diag,map_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  have hi : axis i ≠ 0 := fun he => by simpa [axis] using congrFun he i
  have h := (F ξ).pos _ (hc x ξ) (axis i) hi
  rw [tensor_entry]
  simpa only [jet,horizontal_apply,horizontal_space] using h

theorem tensor_pair (θ : Tensor R) :
    Continuous (fun p : Ω × X => eval p.2 (pair θ (spatialTensor H hp hc p.1))) := by
  simp only [pair,map_sum,map_mul,tensor_entry]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (((smooth (θ i j)).continuous).comp continuous_snd).mul (horizontal_entry H hc _ _)

#print axioms tensor_entry
#print axioms tensor_trace
#print axioms tensor_pair

end LocalAction

end ADM.Slice
