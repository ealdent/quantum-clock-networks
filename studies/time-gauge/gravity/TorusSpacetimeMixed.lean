import TorusSpacetimeCodazzi
import TorusSpacetimeTrace

/-! # The other mixed component, including the nonconstant shift -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem mixed_contract (j : I) :
    (∑ i, ∑ k, f.m.G k i j * f.B i k) =
      (∑ i, ∑ k, f.A i k * f.m.G k i j) + ∑ i, ∑ k, f.J i k * f.m.G i k j := by
  simp only [B,mul_add,sum_add_distrib]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem acceleration_shift (j : I) :
    (∑ i, f.a i * f.B i j) = (∑ i, f.K i j * f.raised i) + ∑ i, f.a i * f.J j i := by
  simp only [B,mul_add,sum_add_distrib,← f.acc_contract j,f.K_sym j]

theorem mixed_shift (j : I) :
    (∑ i, chart.d i (f.B i j)) + (∑ i, trace f.m.G i * f.B i j) =
    (∑ i, chart.d i (f.A i j)) + (∑ i, trace f.m.G i * f.A i j) +
      (∑ i, chart.d i (f.J j i)) + ∑ i, f.J j i * trace f.m.G i := by
  simp only [B,mul_add,map_add,sum_add_distrib]
  rw [add_add_add_comm,add_assoc (_+_),show (∑ i, f.J j i * trace f.m.G i) =
    ∑ i, trace f.m.G i * f.J j i from sum_congr rfl fun _ _ => mul_comm _ _]

end Leaf

theorem trace_identity {F : ℝ → Leaf} {Λ : R} (h : Evolution F Λ) (j : I)
    (hG : ∀ i, ∃ v, Normal (F 0) (fun t => (F t).m.G i i j) v) :
    (∑ i, nD (F 0) (fun t => (F t).m.G i i j)) = (F 0).traceRate j := by
  choose v hv using hG
  have he := Normal.sum hv
  have eq : (fun t => ∑ i, (F t).m.G i i j) = fun t => trace (F t).m.G j :=
    funext fun t => sum_congr rfl fun i _ => (F t).m.torsion i i j
  rw [eq] at he
  simp only [fun i => (hv i).read]
  exact he.unique (h.trace_G j)

theorem mixed_right {F : ℝ → Leaf} {Λ : ℝ} (h : Evolution F (constR R Λ))
    (hv : (F 0).Vacuum Λ) (j : I)
    (hG : ∀ i, ∃ v, Normal (F 0) (fun t => (F t).m.G i i j) v) :
    ric F (some j) none = 0 := by
  have opp (x y : R) : -x * y = -(x*y) := by ring
  have hm := (F 0).mixed_shift j
  have he := hv.mixed j
  rw [ric,Fintype.sum_option,repeat_zero,zero_add]
  simp only [riemann,eD,Leaf.gamma,Leaf.bracket,sum_sub_distrib,Fintype.sum_option,
    opp,sum_neg_distrib,sum_add_distrib,← mul_sum]
  rw [trace_identity h j hG,Leaf.contract_trace _ (fun k => (F 0).B k j),
    Leaf.mixed_contract,Leaf.acceleration_shift,Leaf.traceRate]
  simp only [Leaf.S,diag,map_sum,sum_add_distrib]
  apply eval_ext
  intro x
  have hm' := congrArg (eval x) hm
  have he' := congrArg (eval x) he
  simp only [map_add,map_sub,map_neg,map_mul,map_zero] at hm' he' ⊢
  linear_combination hm' + he'

#print axioms trace_identity
#print axioms mixed_right

end ADM.Quantum.TorusAtlas.Spacetime
