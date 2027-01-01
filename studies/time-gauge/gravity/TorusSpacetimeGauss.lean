import TorusSpacetimeKoszul
import TorusSpacetimeLapse

/-! # The two curvature contractions in the spatial Einstein equation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000


namespace Leaf
variable (f : Leaf)

theorem contract_trace (v : Vec R) :
    (∑ i, ∑ k, v k * f.m.G i i k) = ∑ i, trace f.m.G i * v i := by
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by
    rw [trace,diag,sum_mul]
    exact sum_congr rfl fun i _ => by rw [slice,f.m.torsion i i k,mul_comm]

theorem contract_G (j i : I) :
    (∑ k, (chart.d k (f.m.G k j i) - chart.d j (f.m.G k k i) +
        ∑ l, (f.m.G l j i * f.m.G k k l - f.m.G l k i * f.m.G k j l))) =
      ricci chart f.m.G j i := by
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [contract_trace f (fun k => f.m.G k j i)]
  have hd : (∑ k, chart.d j (f.m.G k k i)) = chart.d j (trace f.m.G i) := by
    rw [trace,diag,map_sum]
    exact sum_congr rfl fun k _ => by rw [slice,f.m.torsion k k i]
  have he : (∑ k, ∑ l, f.m.G l k i * f.m.G k j l) =
      ∑ k, act (f.m.G k) (slice f.m.G k) j i :=
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_comm _ _
  rw [hd,he]
  simp only [ricci,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_apply,
    sum_add_distrib,sum_sub_distrib,dT,jac]
  abel

theorem contract_K (j i : I) :
    (∑ k, f.K k i * f.A k j) = act f.K f.A j i := by
  rw [KA_sym]
  exact sum_congr rfl fun k _ => by rw [f.K_sym k i]

end Leaf

variable {F : ℝ → Leaf} {Λ : R}

/-- Spatial trace of R^k_{ikj}. -/
theorem gauss (F : ℝ → Leaf) (i j : I) :
    let f := F 0
    (∑ k, riemann F (some k) (some i) (some k) (some j)) =
      ricci chart f.m.G j i + f.S * f.K j i - act f.K f.A j i := by
  dsimp only
  rw [← Leaf.contract_G,← Leaf.contract_K,Leaf.S,diag,sum_mul,← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [riemann,eD,Fintype.sum_option,Leaf.gamma,Leaf.bracket,zero_mul,sub_zero]
  ring

/-- Normal component Rⁿ_{inj}. The spatial derivative of the normal
acceleration cancels the lapse Hessian in the canonical rate of K. -/
theorem radial (h : Evolution F Λ) (i j : I) :
    let f := F 0
    riemann F none (some i) none (some j) =
      Λ * f.m.q j i - ricci chart f.m.G j i - f.S * f.K j i + act f.K f.A j i := by
  dsimp only
  have he := (F 0).lapse_hessian j i
  have hJ : act (F 0).K (transpose (F 0).J) j i =
      ∑ k, (F 0).J i k * (F 0).K j k :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have hB : (∑ k, (F 0).B k i * (F 0).K j k) =
      act (F 0).K (F 0).A j i + act (F 0).K (transpose (F 0).J) j i := by
    simp only [Leaf.B,add_mul,sum_add_distrib,hJ]
    exact congrArg (· + _) (sum_congr rfl fun _ _ => mul_comm _ _)
  simp only [riemann,eD,Fintype.sum_option,Leaf.gamma,Leaf.bracket,(h.extrinsic j i).read,
    Leaf.kRate,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Leaf.D,
    sum_sub_distrib,hB,mul_zero]
  rw [← he]
  rw [show (∑ k, (F 0).J j k * (F 0).K k i) = act (F 0).J (F 0).K j i from rfl]
  ring

theorem spatial (h : Evolution F Λ) (i j : I) :
    ric F (some i) (some j) = Λ * (F 0).m.q i j := by
  rw [ric,Fintype.sum_option,gauss,radial h,(F 0).m.sq i j]
  ring

#print axioms gauss
#print axioms radial
#print axioms spatial

end ADM.Quantum.TorusAtlas.Spacetime
