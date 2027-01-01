import GowdyOperatorGraph
import GowdyOperatorAverage

/-!
# Closed symmetric operators on the translation-fixed physical space
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000
namespace Prescription

variable (A : Prescription)

def physicalGraph : Submodule ℂ (fixed × fixed) :=
  A.graph.comap (fixed.subtype.prodMap fixed.subtype)

theorem mem_physicalGraph (x : fixed × fixed) :
    x ∈ A.physicalGraph ↔ (x.1.val,x.2.val) ∈ A.graph := Iff.rfl

theorem physical_zero (x : fixed × fixed) (hx : x ∈ A.physicalGraph) (h : x.1 = 0) :
    x.2 = 0 := by
  apply Subtype.ext
  exact A.graph_zero (x.1.val,x.2.val) hx (congrArg Subtype.val h)

def physical := A.physicalGraph.toLinearPMap

theorem physical_graph : A.physical.graph = A.physicalGraph :=
  A.physicalGraph.toLinearPMap_graph_eq A.physical_zero

theorem physical_closed : IsClosed (A.physical.graph : Set (fixed × fixed)) := by
  rw [A.physical_graph]
  have h : Continuous (fun x : fixed × fixed => (x.1.val,x.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact A.graph_closed.preimage h

theorem physical_symmetric (v w : A.physical.domain) :
    ⟪v.val,A.physical w⟫_ℂ = ⟪A.physical v,w.val⟫_ℂ := by
  have h := A.physical.mem_graph v
  have k := A.physical.mem_graph w
  rw [A.physical_graph,A.mem_physicalGraph] at h k
  exact A.graph_sym h k

theorem projected_gen (w : Modes) : (projected (gen w),projected (A.act w)) ∈ A.physical.graph := by
  rw [A.physical_graph,A.mem_physicalGraph]
  change (average (gen w),average (A.act w)) ∈ A.graph
  refine average_preserves A.graph A.graph_closed (v := gen w) (w := A.act w) ?_
  intro θ
  rw [shift]
  exact A.graph_rotate (x := (gen w,A.act w)) (angles θ) (A.graph_gen w)

theorem projected_mem (w : Modes) : projected (gen w) ∈ A.physical.domain :=
  LinearPMap.mem_domain_iff.mpr ⟨_,A.projected_gen w⟩

theorem physical_orthogonal : A.physical.domainᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hg (w : Modes) : ⟪x.val,gen w⟫_ℂ = 0 := by
    have e : ⟪x,projected (gen w)⟫_ℂ = 0 := by
      rw [← inner_conj_symm,(A.physical.domain.mem_orthogonal x).mp hx _ (A.projected_mem w),
        map_zero]
    rw [inner_projected] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast
      (show (2:ℝ) * Real.pi ≠ 0 by positivity))
  have h : ⟪x.val,x.val⟫_ℂ = 0 :=
    gen_induction (P := fun v => ⟪x.val,v⟫_ℂ = 0) x.val
      (isClosed_eq (by fun_prop) continuous_const) hg (inner_zero_right _)
      (fun a b p q => by simp only [inner_add_right,p,q,add_zero])
      (fun c a p => by simp only [inner_smul_right,p,mul_zero])
  exact Subtype.ext (inner_self_eq_zero.mp h)

theorem physical_dense : Dense (A.physical.domain : Set fixed) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← A.physical.domain.orthogonal_orthogonal_eq_closure,A.physical_orthogonal]
  simp

theorem act_fixed : A.act rest ∈ fixed := by
  intro δ
  have e : turn (angles δ) rest = rest := Subtype.ext (funext fun i => rot_origin _)
  rw [shift,A.rotate_act,e]

def onVacuum : fixed := ⟨A.act rest,A.act_fixed⟩

theorem vacuum_graph : (Physical.vacuum,A.onVacuum) ∈ A.physical.graph := by
  rw [A.physical_graph,A.mem_physicalGraph]
  change (vacuumKet,A.act rest) ∈ A.graph
  rw [←gen_rest]
  exact A.graph_gen rest

theorem vacuum_mem : Physical.vacuum ∈ A.physical.domain :=
  LinearPMap.mem_domain_iff.mpr ⟨_,A.vacuum_graph⟩

theorem vacuum_action : A.physical ⟨Physical.vacuum,A.vacuum_mem⟩ = A.onVacuum := by
  obtain ⟨v,hv,h⟩ := (A.physical.mem_graph_iff).mp A.vacuum_graph
  have e : v = ⟨Physical.vacuum,A.vacuum_mem⟩ := Subtype.ext hv
  rw [←e]
  exact h

end Prescription
#print axioms Prescription.physical_closed
#print axioms Prescription.physical_symmetric
#print axioms Prescription.projected_gen
#print axioms Prescription.projected_mem
#print axioms Prescription.physical_dense
#print axioms Prescription.act_fixed
#print axioms Prescription.vacuum_graph
#print axioms Prescription.vacuum_mem
#print axioms Prescription.vacuum_action
end ADM.Gowdy.Operator
