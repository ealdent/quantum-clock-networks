import TorusSpacetimeFrame
import TorusSpacetimeLapse

/-! # Differentiating the spatial connection trace in the normal direction -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

def traceRate (j : I) :=
  chart.d j f.S + f.a j * f.S +
  ∑ k, (chart.d k (f.J j k) + f.a k * f.J j k + f.J j k * trace f.m.G k)

theorem trace_eq (j : I) : f.m.w * chart.d j f.m.v = trace f.m.G j := by
  rw [f.m.parallel,← mul_assoc,mul_comm f.m.w,f.m.volume,one_mul]
  rfl

theorem trace_rate_eq (j : I) :
    -(f.S + diag f.J) * f.m.w * chart.d j f.m.v +
      f.m.w * (chart.d j ((f.S + diag f.J) * f.m.v) +
      f.a j * ((f.S + diag f.J) * f.m.v) +
      ∑ k, f.J j k * chart.d k f.m.v) = f.traceRate j := by
  have hv : ∑ k, f.J j k * chart.d k f.m.v =
      f.m.v * ∑ k, f.J j k * trace f.m.G k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [f.m.parallel k,mul_left_comm]; rfl
  rw [traceRate,sum_add_distrib,f.shift_div,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,map_add,hv]
  apply eval_ext
  intro x
  have he := congrArg (eval x) f.m.volume
  simp only [map_mul,map_add,map_neg,map_one] at he ⊢
  linear_combination (eval x (chart.d j f.S) + eval x (chart.d j (diag f.J)) +
    eval x (f.a j)*eval x f.S + eval x (f.a j)*eval x (diag f.J) +
    eval x (∑ k, f.J j k * trace f.m.G k)) * he

end Leaf

theorem Evolution.trace_G {F : ℝ → Leaf} {Λ : R} (h : Evolution F Λ) (j : I) :
    Normal (F 0) (fun t => trace (F t).m.G j) ((F 0).traceRate j) := by
  have he := h.reciprocal.mul (h.volume.spatial j)
  simp only [Leaf.trace_eq] at he
  rw [Leaf.trace_rate_eq] at he
  exact he

#print axioms Evolution.trace_G

end ADM.Quantum.TorusAtlas.Spacetime
