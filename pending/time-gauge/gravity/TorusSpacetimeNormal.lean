import TorusSpacetimeGauss
import TorusSpacetimeConstraint

/-! # Contract the temporal curvature to the vacuum normal equation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem normal_product :
    (∑ i, ∑ k, f.A k i * f.B i k) =
      diag (act f.A f.A) + ∑ i, ∑ k, f.J i k * f.A i k := by
  simp only [B,mul_add,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [sum_comm]
    rfl
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end Leaf

theorem normal {F : ℝ → Leaf} {Λ : ℝ}
    (h : Evolution F (constR R Λ)) (hv : (F 0).Vacuum Λ) :
    ric F none none = -constR R Λ := by
  have hn : (∑ i, nD (F 0) (fun t => (F t).A i i)) =
      (F 0).d + 3*constR R Λ - (F 0).S^2 := by
    have he := Normal.sum (fun i => h.shape i i)
    simp only [fun i => (h.shape i i).read]
    exact he.unique h.expansion
  have he := (F 0).acceleration
  simp only [sum_add_distrib] at he
  have opp (x y : R) : -x * y = -(x*y) := by ring
  rw [ric,Fintype.sum_option,repeat_zero,zero_add]
  simp only [riemann,eD,Leaf.gamma,Leaf.bracket,sum_sub_distrib,Fintype.sum_option,
    zero_mul,zero_add,opp,sum_neg_distrib,sum_add_distrib]
  rw [hn,Leaf.contract_trace,Leaf.normal_product,hv.hamiltonian]
  apply eval_ext
  intro x
  have he' := congrArg (eval x) he
  simp only [map_add,map_sub,map_neg,map_mul,map_ofNat] at he' ⊢
  linear_combination he'

#print axioms normal

end ADM.Quantum.TorusAtlas.Spacetime
