import DeSitterWickOperator

/-! # Closing the graph on the translation-fixed Hilbert space -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)

variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (h : Decay e B)

def graph := (operator e c t B h).graph.topologicalClosure

theorem graph_test (w : Balanced e) :
    (prepared e c t w,output e c t B h w) ∈ graph e c t B h :=
  Submodule.le_topologicalClosure _ (operator_test e c t B h w)

theorem graph_symmetric (hh : Hermitian e B) {x y : ↥(fixed e) × ↥(fixed e)}
    (hx : x ∈ graph e c t B h) (hy : y ∈ graph e c t B h) :
    ⟪x.2,y.1⟫_ℂ = ⟪x.1,y.2⟫_ℂ := by
  change x ∈ closure ((operator e c t B h).graph : Set (↥(fixed e) × ↥(fixed e))) at hx
  change y ∈ closure ((operator e c t B h).graph : Set (↥(fixed e) × ↥(fixed e))) at hy
  refine closure_minimal (s := ((operator e c t B h).graph : Set (↥(fixed e) × ↥(fixed e))))
    (t := {x : ↥(fixed e) × ↥(fixed e) | ⟪x.2,y.1⟫_ℂ = ⟪x.1,y.2⟫_ℂ}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hx
  intro a ha
  refine closure_minimal (s := ((operator e c t B h).graph : Set (↥(fixed e) × ↥(fixed e))))
    (t := {y : ↥(fixed e) × ↥(fixed e) | ⟪a.2,y.1⟫_ℂ = ⟪a.1,y.2⟫_ℂ}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hy
  intro b hb
  obtain ⟨u,hu,hau⟩ := (operator e c t B h).mem_graph_iff.mp ha
  obtain ⟨v,hv,hbv⟩ := (operator e c t B h).mem_graph_iff.mp hb
  simp only [Set.mem_setOf_eq,← hu,← hv,← hau,← hbv]
  exact act_symmetric e c t B h hh u v

theorem graph_zero (hh : Hermitian e B) (x : ↥(fixed e) × ↥(fixed e))
    (hx : x ∈ graph e c t B h) (he : x.1 = 0) : x.2 = 0 := by
  apply ext_inner_left ℂ
  exact (dense e c t).induction (P := fun y => ⟪y,x.2⟫_ℂ = ⟪y,(0:fixed e)⟫_ℂ) (by
    intro y hy
    have h₀ : (y,act e c t B h ⟨y,hy⟩) ∈ graph e c t B h :=
      Submodule.le_topologicalClosure _ ((operator e c t B h).mem_graph ⟨y,hy⟩)
    have hp := graph_symmetric e c t B h hh h₀ hx
    rw [he,inner_zero_right] at hp
    rw [inner_zero_right]
    exact hp.symm) (isClosed_eq (by fun_prop) (by fun_prop))

def closedOp := (graph e c t B h).toLinearPMap

theorem closure_graph (hh : Hermitian e B) :
    (closedOp e c t B h).graph = (operator e c t B h).graph.topologicalClosure :=
  (graph e c t B h).toLinearPMap_graph_eq (graph_zero e c t B h hh)

theorem closure_dense : Dense ((closedOp e c t B h).domain : Set (fixed e)) := by
  refine (dense e c t).mono ?_
  intro x hx
  exact ⟨(x,act e c t B h ⟨x,hx⟩),
    Submodule.le_topologicalClosure _ ((operator e c t B h).mem_graph ⟨x,hx⟩),rfl⟩

theorem closure_symmetric (hh : Hermitian e B) (x y : (closedOp e c t B h).domain) :
    ⟪closedOp e c t B h x,y.val⟫_ℂ = ⟪x.val,closedOp e c t B h y⟫_ℂ := by
  have hx := (closedOp e c t B h).mem_graph x
  have hy := (closedOp e c t B h).mem_graph y
  rw [closure_graph e c t B h hh] at hx hy
  exact graph_symmetric e c t B h hh hx hy

theorem closure_closed (hh : Hermitian e B) :
    IsClosed ((closedOp e c t B h).graph : Set (↥(fixed e) × ↥(fixed e))) := by
  rw [closure_graph e c t B h hh]
  exact Submodule.isClosed_topologicalClosure _

#print axioms graph_zero
#print axioms closure_graph
#print axioms closure_dense
#print axioms closure_symmetric
#print axioms closure_closed
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
