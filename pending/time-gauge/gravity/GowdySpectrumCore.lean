import GowdySpectrumSelfAdjoint

/-!
# Core, uniqueness and orientation

On the original common domain the accumulated mean has a unique
self-adjoint realization. The forward Friedrichs construction agrees
with it, and reversing the area endpoints negates its entire graph.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


theorem metric_unique (A : Prescription) (S : LinearPMap ℂ (↥fixed) (↥fixed))
    (hS : S.IsFormalAdjoint S) (he : A.metricMean ≤ S) : S = A.metricMean := by
  refine le_antisymm (LinearPMap.le_of_le_graph ?_) he
  rintro ⟨x,y⟩ h
  rw [metric_graph_iff]
  intro w
  obtain ⟨u,hu,eu⟩ := S.mem_graph_iff.mp h
  obtain ⟨v,hv,ev⟩ := S.mem_graph_iff.mp (LinearPMap.le_graph_of_le he (metric_gen A w))
  change u.val = x at hu
  change v.val = avgMap (gen w) at hv
  change S u = y at eu
  change S v = period⁻¹ • avgMap (A.act w) at ev
  rw [←hu,←hv,←eu,←ev]
  exact (hS v u).symm

variable {s a t : ℝ}

theorem friedrichs_eq (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    friedrichs hs ha ht hat = (accumulated hs ha ht).metricMean :=
  metric_unique _ _ (forward hs ha ht hat).data.op_symmetric (friedrichs_extends hs ha ht hat)

def gammaCore (s a t : ℝ) : LinearPMap ℂ (↥fixed) (↥fixed) := ⟨test,gammaChange s a t⟩

theorem gamma_closure (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    (gammaCore s a t).graph.topologicalClosure = (accumulated hs ha ht).metricMean.graph := by
  let A := accumulated hs ha ht
  apply le_antisymm
  · refine closure_minimal ?_ A.metric_closed
    intro p hp
    obtain ⟨v,rfl⟩ := (gammaCore s a t).mem_graph_iff'.mp hp
    exact gamma_agrees hs ha ht v
  · rintro ⟨x,y⟩ h
    rw [A.metric_graph,← A.restricted_closure] at h
    let K := (gammaCore s a t).graph.topologicalClosure
    let f := fun z : (↥fixed) × (↥fixed) => (z.1,period⁻¹ • z.2)
    have hc : Continuous f :=
      continuous_fst.prodMk (continuous_const.smul continuous_snd)
    have he : (A.restricted.graph : Set _) ⊆ f ⁻¹' (K : Set _) := by
      intro p hp
      obtain ⟨v,rfl⟩ := A.restricted.mem_graph_iff'.mp hp
      change (v.val,period⁻¹ • A.evaluate v) ∈ K
      apply (gammaCore s a t).graph.le_topologicalClosure
      have eh := (gammaCore s a t).mem_graph v
      change (v.val,period⁻¹ • motion s a t v) ∈ _ at eh
      rw [motion_eq hs ha ht] at eh
      exact eh
    have hc' := closure_minimal he
      ((gammaCore s a t).graph.isClosed_topologicalClosure.preimage hc) h
    change (x,period⁻¹ • (period • y)) ∈ K at hc'
    rwa [inv_smul_smul₀ period_ne] at hc'

theorem gamma_unique (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (S : LinearPMap ℂ (↥fixed) (↥fixed)) (hS : IsSelfAdjoint S)
    (he : ∀ x : test, (x.val,gammaChange s a t x) ∈ S.graph) :
    S = (accumulated hs ha ht).metricMean := by
  have h : (accumulated hs ha ht).metricMean ≤ S := by
    apply LinearPMap.le_of_le_graph
    rw [←gamma_closure]
    refine closure_minimal ?_ hS.isClosed
    intro p hp
    obtain ⟨v,rfl⟩ := (gammaCore s a t).mem_graph_iff'.mp hp
    exact he v
  have hd : Dense (S.domain : Set fixed) := (accumulated hs ha ht).metric_dense.mono h.1
  have hformal := LinearPMap.adjoint_isFormalAdjoint hd
  rw [LinearPMap.isSelfAdjoint_def.mp hS] at hformal
  exact metric_unique _ _ hformal h

theorem equal_action (hs : 0 < s) (ha : 0 < a) (w : Modes) :
    (accumulated hs ha ha).act w = 0 :=
  add_left_cancel (by simpa only [add_zero] using add_actions hs ha ha ha w :
    (accumulated hs ha ha).act w + (accumulated hs ha ha).act w =
    (accumulated hs ha ha).act w + 0)

theorem reverse_action (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (w : Modes) :
    (accumulated hs ht ha).act w = -(accumulated hs ha ht).act w :=
  eq_neg_of_add_eq_zero_left ((add_actions hs ht ha ht w).trans (equal_action hs ht w))

theorem reverse_graph (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : fixed) :
    (x,y) ∈ (accumulated hs ht ha).metricMean.graph ↔
    (x,-y) ∈ (accumulated hs ha ht).metricMean.graph := by
  rw [metric_graph_iff,metric_graph_iff]
  simp only [reverse_action hs ha ht,map_neg,smul_neg,inner_neg_left,inner_neg_right,neg_eq_iff_eq_neg]

theorem equal_graph (hs : 0 < s) (ha : 0 < a) (x y : fixed) :
    (x,y) ∈ (accumulated hs ha ha).metricMean.graph ↔ y = 0 := by
  have h : (x,(0:fixed)) ∈ (accumulated hs ha ha).metricMean.graph := by
    rw [metric_graph_iff]
    simp only [equal_action,map_zero,smul_zero,inner_zero_right,inner_zero_left,implies_true]
  exact ⟨fun hy => (accumulated hs ha ha).metricMean.mem_graph_snd_inj hy h rfl,
    fun hy => hy.symm ▸ h⟩

#print axioms friedrichs_eq
#print axioms gamma_closure
#print axioms gamma_unique
#print axioms reverse_graph
#print axioms equal_graph
end ADM.Gowdy.Operator.Spectrum
