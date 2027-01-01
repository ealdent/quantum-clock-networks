import ExpandingFourthBase

/-! # Ricci symmetry and the curvature covector on a commutative spatial chart -/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value
open Finset

section Tensor
variable {S : Type} [CommRing S] [Algebra ℝ S] {C : Chart S} (m : Metric C)

/-- Parallel nonzero volume and commuting partial derivatives make the
connection trace closed. -/
theorem closed_trace (i j : I) :
    C.d i (trace m.G j) = C.d j (trace m.G i) := by
  have p (k : I) : C.d k m.v = m.v * trace m.G k := m.parallel _
  have e : C.d i (m.v * trace m.G j) = C.d j (m.v * trace m.G i) := by
    rw [← p,← p,C.commute i j]
  rw [Derivation.leibniz,Derivation.leibniz,p,p] at e
  simp only [smul_eq_mul] at e
  have h : m.v * (C.d i (trace m.G j) - C.d j (trace m.G i)) = 0 := by
    linear_combination e
  apply sub_eq_zero.mp
  exact (one_mul _).symm.trans (by rw [← m.volume,mul_comm m.v,mul_assoc,h,mul_zero])

theorem symmetric_ricci : Sym (ricci C m.G) := by
  intro i j
  have e : (∑ k, ∑ l, m.G k i l * m.G l k j) =
      ∑ k, ∑ l, m.G k j l * m.G l k i := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [m.torsion l i k,m.torsion k l j,mul_comm]
  have h (k : I) := m.torsion k i j
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,dT,Pi.smul_apply,smul_eq_mul,
    ADM.act,slice,ADM.jac,sum_sub_distrib]
  rw [e,closed_trace m i j]
  simp only [h]

/-- In the covariant metric coordinate the derivative of +∫vR is the
negative of the twice-raised, densitized Einstein tensor. -/
def einstein : Symbol.Field S :=
  (m.v • ((half S * m.ric) • m.b - both m.b (ricci C m.G)), 0)

theorem einstein_sym : Sym (einstein m).1 := by
  intro i j
  simp only [einstein,Pi.smul_apply,Pi.sub_apply,m.sb i j,both_sym _ (symmetric_ricci m) i j]

theorem inverse_lower : both m.b m.q = m.b := by
  rw [both_act,sym_transpose m.sb,← act_assoc,m.inverse,delta_act]

theorem einstein_test (H : Tensor S) :
    pair (einstein m).1 H = m.dv (both m.b H) * m.ric -
      m.v * pair (both m.b H) (ricci C m.G) := by
  rw [Metric.dv,pair_both _ _ _ m.sb,inverse_lower,pair_comm H m.b,
    pair_comm (both m.b H),pair_both _ _ _ m.sb,pair_comm H (both _ _)]
  change pair (m.v • (_ - _)) H = _
  rw [ADM.scale_pair,sub_pair,ADM.scale_pair]
  ring

/-- Ricci squared minus 3/8 times scalar curvature squared. -/
def invariant : S := pair (both m.b (ricci C m.G)) (ricci C m.G) - constR S (3/8) * m.ric^2

theorem einstein_trace :
    pair (einstein m).1 m.q = m.v * (3 * half S * m.ric - m.ric) := by
  rw [einstein_test,inverse_lower,Metric.dv,m.trace_dim,Metric.ric]
  ring

theorem einstein_lower :
    both m.q (einstein m).1 = m.v • ((half S * m.ric) • m.q - ricci C m.G) := by
  simp only [einstein,both_mul,both_sub,m.lower_inverse,both_cancel _ _ m.reverse]

theorem einstein_ricci :
    pair (einstein m).1 (ricci C m.G) =
      m.v * (half S * m.ric^2 - pair (both m.b (ricci C m.G)) (ricci C m.G)) := by
  simp only [einstein,ADM.scale_pair,sub_pair,Metric.ric]
  ring

end Tensor

#print axioms closed_trace
#print axioms symmetric_ricci
#print axioms einstein_sym
#print axioms einstein_test
#print axioms einstein_lower
#print axioms einstein_ricci
end ADM.Quantum.Response.Fourth
