import ExpandingFourthTensor

/-! # The exact trace-reversed curvature square and the tested first variation -/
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

section Chart
variable {S : Type} [CommRing S] [Algebra ℝ S] {C : Chart S} (m : Metric C)

theorem einstein_norm :
    pair (einstein m).1 (Symbol.K m (einstein m).1) = m.v^2 * invariant m := by
  have h : constR S (3/8) = 3 * half S ^ 3 := by
    rw [show (3/8:ℝ) = 3*(1/2)^3 by norm_num]
    simp only [constR,half,map_mul,map_pow,map_ofNat]
  rw [Symbol.K,pair_sub,einstein_lower,pair_mul,pair_sub,pair_mul,pair_mul,
    pair_comm m.q,einstein_trace,einstein_ricci,invariant,h]
  linear_combination (-3 * half S * (half S - 1) * m.v^2 * m.ric^2) * (two_half (R := S))

theorem einstein_contraction (N : S) :
    Symbol.contract (einstein m) (Symbol.A m N (einstein m)) =
      N * (m.v * invariant m) := by
  rw [Symbol.contract,Symbol.A_eq]
  change pair (einstein m).1 ((N*m.w) • Symbol.K m (einstein m).1) +
    0 * (N * half S * m.w * 0) = _
  rw [zero_mul,add_zero,pair_mul,einstein_norm]
  linear_combination N * m.v * invariant m * m.volume

private theorem grad0 : grad C 0 = 0 := funext fun _ => map_zero _
private theorem grad1 : grad C 1 = 0 := funext fun _ => Derivation.map_one_eq_zero _
omit [Algebra ℝ S] in
private theorem outer0 : outer (0:Vec S) 0 = 0 := by
  funext i j
  simp [outer]
omit [Algebra ℝ S] in
private theorem dot0 (X : Vec S) : dot 0 X = 0 := by simp [dot]

theorem einstein_potential (s : State S) (l : Integral C) (h : Symbol.Field S)
    (hz : s.φ = 0) (hv : s.V = 0) (hd : s.Vφ = 0) :
    m.dPotential s 0 l 1 h.1 h.2 = -Symbol.test l (einstein m) h := by
  have e : applyVec m.b 0 = 0 := by ext i; simp [applyVec]
  have d (X : Vec S) : dot X 0 = 0 := by rw [dot_comm,dot0]
  rw [Metric.dPotential,Symbol.test,← map_neg]
  apply congrArg l.avg
  rw [Symbol.contract,einstein_test]
  have hp : (einstein m).2 = 0 := rfl
  simp only [Metric.potentialLocal,Metric.normGrad,hp,hz,hv,hd,grad0,grad1,dot0,e,d,outer0,
    constR,map_zero,pair_zero]
  ring

end Chart

#print axioms einstein_norm
#print axioms einstein_contraction
#print axioms einstein_potential
end ADM.Quantum.Response.Fourth
