import LapseBudgetSeries

/-! # Closed operators cannot be singular on the entire series domain -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Mode → E} {C : ℝ}

/-- The graph may already be the closure of the proposed spatial
    generator. Complex linearity and symmetry are not needed here. -/
structure ClosedAction (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  graph : Submodule ℝ (E × E)
  closed : IsClosed (graph : Set (E × E))
  single : ∀ {x y z : E}, (x,y) ∈ graph → (x,z) ∈ graph → y = z


variable {D : ClosedAction E} {T : Coeff →L[ℝ] E} {Y : Coeff → E}

def induced (h : ∀ a, (T a,Y a) ∈ D.graph) : Coeff →ₗ[ℝ] E where
  toFun := Y
  map_add' a b := D.single (h (a+b)) (by
    rw [map_add]
    exact D.graph.add_mem (h a) (h b))
  map_smul' r a := D.single (h (r • a)) (by
    rw [map_smul,RingHom.id_apply]
    exact D.graph.smul_mem r (h a))

theorem bounded_output (h : ∀ a, (T a,Y a) ∈ D.graph) :
    ∃ B ≥ 0, ∀ k, ‖Y (pin k)‖ ≤ B := by
  let L := induced h
  have hc : Continuous L := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro a x y ha hy
    apply D.single _ (h x)
    have ht := ((T.continuous.tendsto x).comp ha).prodMk_nhds hy
    exact D.closed.mem_of_tendsto ht (Eventually.of_forall fun n => h (a n))
  let B : Coeff →L[ℝ] E := ⟨L,hc⟩
  refine ⟨‖B‖,norm_nonneg _,fun k => ?_⟩
  have hb := B.le_opNorm (pin k)
  rw [pin_norm,mul_one] at hb
  exact hb

theorem domain_limit {V : Mode → E} (hu : ∀ k, ‖U k‖ ≤ C)
    (hp : ∀ k, (U k,V k) ∈ D.graph)
    (hd : ∀ a : Coeff, ∃ y, ((∑' k, a k • U k),y) ∈ D.graph) :
    ∃ B ≥ 0, ∀ k, ‖V k‖ ≤ B := by
  choose Y hY using hd
  have ht : ∀ a, (synth hu a,Y a) ∈ D.graph := hY
  obtain ⟨B,hb,h⟩ := bounded_output ht
  refine ⟨B,hb,fun k => ?_⟩
  have hk := ht (pin k)
  rw [synth_pin] at hk
  rw [D.single (hp k) hk]
  exact h k


#print axioms bounded_output
#print axioms domain_limit

end ADM.LapseShell.Budget
