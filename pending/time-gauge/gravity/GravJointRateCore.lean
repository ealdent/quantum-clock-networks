import GravJointRateFlow

/-! # The corrected metric rate on the simultaneous stationary quotient -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open GravStationary (Test lift lift_induction physical conjugate conjugate_at physical_lift
  real_ext at_monomial universal universal_eval)
open HalfFock.Dilation (physicalCore physicalGraph physical_generator physical_selfadjoint)
open Stationary (Critical)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Critical u)

theorem conjugate_lift (n : ℕ) (p : Stationary.Test u) :
    universal u r (conjugate u r (lift u n p)) =
      monomial n (coefficient • corrected (Stationary.physical u r p)) := by
  apply real_ext
  intro w
  rw [universal_eval,conjugate_at,physical_lift,map_smul,at_monomial,smul_comm]

theorem packet_conjugate_lift (n : ℕ) (p : Stationary.Test u) :
    packet u r (conjugate u r (lift u n p)) =
      tensor (coefficient • WJ (corrected (Stationary.physical u r p))) (WJ (X^n)) := by
  rw [packet_apply,conjugate_lift,J_monomial,map_smul]

theorem packet_derivative (p : Test u) :
    HasDerivAt (fun s => evolve s (packet u r p)) (Complex.I • packet u r (conjugate u r p)) 0 := by
  refine lift_induction u (fun q =>
    HasDerivAt (fun s => evolve s (packet u r q)) (Complex.I • packet u r (conjugate u r q)) 0)
    ?_ ?_ ?_ p
  · intro n q
    rw [packet_lift,packet_conjugate_lift]
    exact tensor_derivative _ _ _ ((physicalCore (3/2)).le_topologicalClosure
      ⟨Stationary.physical u r q,rfl⟩)
  · intro x y hx hy
    simp only [map_add,smul_add]
    exact hx.fun_add hy
  · intro a x hx
    simp only [map_smul]
    rw [smul_comm Complex.I a]
    exact hx.const_smul a

def core : Submodule ℂ (Space × Space) :=
  LinearMap.range ((packet u r).prod ((packet u r).comp (conjugate u r)))

def graph := (core u r).topologicalClosure

theorem graph_packet (p : Test u) :
    (packet u r p,packet u r (conjugate u r p)) ∈ graph u r :=
  (core u r).le_topologicalClosure ⟨p,rfl⟩

theorem graph_induction {x y : Space} (h : (x,y) ∈ graph u r)
    {C : Space × Space → Prop} (hc : IsClosed {v | C v})
    (hp : ∀ p, C (packet u r p,packet u r (conjugate u r p))) : C (x,y) := by
  refine closure_minimal (s:=(core u r : Set (Space × Space))) ?_ hc h
  rintro _ ⟨p,rfl⟩
  exact hp p

/-- Every one-dimensional graph pair times a Chern monomial lies
in the closure of the actual metric-rate graph. -/
theorem graph_tensor (x y : Weighted) (h : (x,y) ∈ physicalGraph (3/2)) (n : ℕ) :
    (tensor x (WJ (X^n)),tensor y (WJ (X^n))) ∈ graph u r := by
  let f := attach (WJ (X^n))
  have hc : IsClosed {v : Weighted × Weighted | (f v.1,f v.2) ∈ graph u r} :=
    (core u r).isClosed_topologicalClosure.preimage
      ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
  refine closure_minimal (s:=(physicalCore (3/2) : Set (Weighted × Weighted))) ?_ hc h
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,rfl⟩ := Stationary.physical_surj u r p
  have e := graph_packet u r (lift u n q)
  rw [packet_lift,packet_conjugate_lift] at e
  exact e

#print axioms packet_conjugate_lift
#print axioms packet_derivative
#print axioms graph_packet
#print axioms graph_tensor
end ADM.Quantum.GravJoint.Rate
