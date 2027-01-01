import GowdyOperatorSum
import Mathlib.LinearAlgebra.LinearPMap

/-!
# Closed symmetric realizations and independent rotation invariance
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000
namespace Prescription

variable (A : Prescription)

def core : Submodule ℂ (Sector × Sector) :=
  Submodule.span ℂ (Set.range (fun w => (gen w,A.act w)))

def graph := A.core.topologicalClosure

theorem graph_closed : IsClosed (A.graph : Set (Sector × Sector)) :=
  A.core.isClosed_topologicalClosure

theorem graph_gen (w : Modes) : (gen w,A.act w) ∈ A.graph :=
  A.core.le_topologicalClosure (Submodule.subset_span ⟨w,rfl⟩)

theorem graph_induction {P : Sector × Sector → Prop} {x : Sector × Sector} (hx : x ∈ A.graph)
    (hc : IsClosed {y | P y}) (hg : ∀ w, P (gen w,A.act w)) (h0 : P 0)
    (ha : ∀ a b, P a → P b → P (a+b)) (hs : ∀ (c : ℂ) a, P a → P (c • a)) : P x := by
  refine closure_minimal (s := (A.core : Set (Sector × Sector))) ?_ hc hx
  intro y hy
  exact Submodule.span_induction (p := fun y _ => P y)
    (by rintro _ ⟨w,rfl⟩; exact hg w) h0
    (fun a b _ _ => ha a b) (fun c a _ => hs c a) hy

theorem graph_test {x : Sector × Sector} (hx : x ∈ A.graph) (w : Modes) :
    ⟪gen w,x.2⟫_ℂ = ⟪A.act w,x.1⟫_ℂ := by
  refine A.graph_induction (P := fun y => ⟪gen w,y.2⟫_ℂ = ⟪A.act w,y.1⟫_ℂ)
    hx (isClosed_eq (by fun_prop) (by fun_prop)) (A.act_symmetric w) (by simp)
    (fun a b p q => ?_) (fun c a p => ?_)
  · simp only [Prod.snd_add,Prod.fst_add,inner_add_right,p,q]
  · change ⟪gen w,c • a.2⟫_ℂ = ⟪A.act w,c • a.1⟫_ℂ
    simp only [inner_smul_right,p]

theorem graph_sym {x y : Sector × Sector} (hx : x ∈ A.graph) (hy : y ∈ A.graph) :
    ⟪x.1,y.2⟫_ℂ = ⟪x.2,y.1⟫_ℂ := by
  refine A.graph_induction (P := fun z => ⟪z.1,y.2⟫_ℂ = ⟪z.2,y.1⟫_ℂ)
    hx (isClosed_eq (by fun_prop) (by fun_prop)) (A.graph_test hy) (by simp)
    (fun a b p q => ?_) (fun c a p => ?_)
  · simp only [Prod.fst_add,Prod.snd_add,inner_add_left,p,q]
  · change ⟪c • a.1,y.2⟫_ℂ = ⟪c • a.2,y.1⟫_ℂ
    simp only [inner_smul_left,p]

theorem graph_zero (x : Sector × Sector) (hx : x ∈ A.graph) (h : x.1 = 0) : x.2 = 0 := by
  apply ext_inner_left ℂ
  refine fun y => gen_induction (P := fun v => ⟪v,x.2⟫_ℂ = ⟪v,(0:Sector)⟫_ℂ) y
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun w => ?_) (by simp)
    (fun a b p q => by simp only [inner_add_left,p,q])
    (fun c a p => by simp only [inner_smul_left,p])
  dsimp only
  rw [A.graph_test hx w,h,inner_zero_right,inner_zero_right]

theorem graph_rotate (θ : ℕ → ℝ) {x : Sector × Sector} (hx : x ∈ A.graph) :
    (rotate θ x.1,rotate θ x.2) ∈ A.graph := by
  refine A.graph_induction (P := fun y => (rotate θ y.1,rotate θ y.2) ∈ A.graph)
    hx ?_ (fun w => ?_) ?_ (fun a b p q => ?_) (fun c a p => ?_)
  · have hr := (rotate θ).continuous
    exact A.graph_closed.preimage ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd))
  · dsimp only
    rw [rotate_gen,rotate_act]
    exact A.graph_gen _
  · change (rotate θ 0,rotate θ 0) ∈ A.graph
    rw [map_zero]
    exact A.graph.zero_mem
  · simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact A.graph.add_mem p q
  · change (rotate θ (c • a.1),rotate θ (c • a.2)) ∈ A.graph
    rw [map_smul,map_smul]
    exact A.graph.smul_mem c p

/-- A densely defined operator with closed graph on the complete paired tower. -/
def full := A.graph.toLinearPMap

theorem full_graph : A.full.graph = A.graph :=
  A.graph.toLinearPMap_graph_eq A.graph_zero

theorem full_dense : Dense (A.full.domain : Set Sector) := by
  intro x
  refine gen_induction (P := fun y => y ∈ A.full.domain.topologicalClosure) x
    A.full.domain.isClosed_topologicalClosure (fun w => ?_)
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c)
  exact A.full.domain.le_topologicalClosure ⟨(gen w,A.act w),A.graph_gen w,rfl⟩

theorem full_gen (w : Modes) : ∃ v : A.full.domain,
    v.val = gen w ∧ A.full v = A.act w := by
  have h := A.graph_gen w
  rw [←A.full_graph] at h
  exact (A.full.mem_graph_iff).mp h

theorem full_symmetric (v w : A.full.domain) :
    ⟪v.val,A.full w⟫_ℂ = ⟪A.full v,w.val⟫_ℂ := by
  have h := A.full.mem_graph v
  have k := A.full.mem_graph w
  rw [A.full_graph] at h k
  exact A.graph_sym h k

theorem full_closed : IsClosed (A.full.graph : Set (Sector × Sector)) := by
  rw [A.full_graph]
  exact A.graph_closed

/-- The finite coherent span gives exactly this graph upon closure. -/
theorem core_closure : A.core.toLinearPMap.graph.topologicalClosure = A.full.graph := by
  rw [A.full_graph,A.core.toLinearPMap_graph_eq]
  · rfl
  · exact fun x hx => A.graph_zero x (A.core.le_topologicalClosure hx)

end Prescription
#print axioms Prescription.graph_test
#print axioms Prescription.graph_sym
#print axioms Prescription.graph_zero
#print axioms Prescription.graph_rotate
#print axioms Prescription.full_graph
#print axioms Prescription.full_dense
#print axioms Prescription.full_gen
#print axioms Prescription.full_symmetric
#print axioms Prescription.full_closed
#print axioms Prescription.core_closure
end ADM.Gowdy.Operator
