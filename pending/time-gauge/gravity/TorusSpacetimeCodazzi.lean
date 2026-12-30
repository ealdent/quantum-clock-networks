import TorusSpacetimeGauss
import TorusSpacetimeConstraint

/-! # The mixed contraction from the momentum constraint -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem source (j : I) :
    (∑ i, ∑ k, f.A k i * f.m.G i j k) =
    ∑ i, ∑ k, f.A i k * f.m.G k i j := by
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [f.m.torsion i j k]

theorem Vacuum.mixed {f : Leaf} {Λ : ℝ} (hv : f.Vacuum Λ) (j : I) :
    (∑ i, chart.d i (f.A i j)) + (∑ i, trace f.m.G i * f.A i j) -
    (∑ i, ∑ k, f.A i k * f.m.G k i j) = ∑ i, chart.d j (f.A i i) := by
  simpa only [sum_add_distrib,sum_sub_distrib,S,diag,map_sum] using hv.codazzi j

end Leaf

theorem zero_mixed (F : ℝ → Leaf) (j : I) :
    riemann F none none none (some j) = 0 := by
  simp only [riemann,eD,Leaf.gamma,Leaf.bracket,Fintype.sum_option,nD_zero,
    map_zero,sub_zero,zero_add,sum_const_zero,mul_zero,sum_sub_distrib]
  have h := (F 0).acc_contract j
  rw [sub_eq_zero]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans
    (h.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _))

theorem mixed_left {F : ℝ → Leaf} {Λ : ℝ} (hv : (F 0).Vacuum Λ) (j : I) :
    ric F none (some j) = 0 := by
  rw [ric,Fintype.sum_option,zero_mixed,zero_add]
  simp only [riemann,eD,Leaf.gamma,Leaf.bracket,Fintype.sum_option,zero_mul,zero_add,
    sub_zero,sum_add_distrib,sum_sub_distrib]
  rw [Leaf.contract_trace _ (fun k => (F 0).A k j),Leaf.source]
  rw [← sub_eq_zero.mpr (hv.mixed j)]
  ring

#print axioms mixed_left

end ADM.Quantum.TorusAtlas.Spacetime
