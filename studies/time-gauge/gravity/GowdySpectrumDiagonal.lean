import GowdySpectrumSite

/-!
# Exact diagonalization on the whole graph

A finite cutoff containing a given site implements its canonical change
there. Passing first to the full unitary and then to the convergent
operator series gives an identity on the entire graph, in both
directions. The same unitary preserves the residual rotation constraint.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Strict
variable {A : Prescription} (h : Strict A)

theorem cut_fill (f : Word Position₂.h) {i n : ℕ} (hi : i < n) (x : H₂) :
    Product.change (Finset.range n) h.two (fill f i x) =
    fill (Product.change (Finset.range n) h.two f) i (h.two i x) := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    simp [Product.change,fill,hi]
  · simp [Product.change,fill,hj]

theorem cut_site {i n : ℕ} (hi : i < n) (w z : Modes) :
    ⟪A.term w i,cutoff Position₂.h h.two n (gen z)⟫_ℂ =
    ⟪gen w,cutoff Position₂.h h.two n (h.normal.term z i)⟫_ℂ := by
  let v := Product.change (Finset.range n) h.two (pack z)
  have e := inner_fill (pack w) v i (siteEnergy (A.F i) (A.c i) (w.val i)) (v.val i)
  rw [fill_self] at e
  have hv : v.val i = h.two i (coherent (z.val i)) := if_pos (Finset.mem_range.mpr hi)
  rw [hv] at e
  simp only [Prescription.term,localAct,slot_apply,gen,cutoff_ket,h.cut_fill _ hi]
  rw [inner_fill_right (pack w),e]
  congr 1
  exact h.normal_site i (w.val i) (z.val i)

theorem term_move (i : ℕ) (w z : Modes) :
    ⟪A.term w i,h.changeBasis (gen z)⟫_ℂ =
      ⟪gen w,h.changeBasis (h.normal.term z i)⟫_ℂ := by
  have hw := tendsto_const_nhds (x := A.term w i) |>.inner (𝕜 := ℂ)
    (implement_tendsto _ _ h.allowed (gen z))
  have hz := tendsto_const_nhds (x := gen w) |>.inner (𝕜 := ℂ)
    (implement_tendsto _ _ h.allowed (h.normal.term z i))
  exact tendsto_nhds_unique (hw.congr' ((eventually_gt_atTop i).mono
    fun _ hn => h.cut_site hn w z)) hz

theorem action_move (w z : Modes) :
    ⟪A.act w,h.changeBasis (gen z)⟫_ℂ =
      ⟪gen w,h.changeBasis (h.normal.act z)⟫_ℂ := by
  have hw := (A.act_limit w).inner (𝕜 := ℂ) (tendsto_const_nhds (x := h.changeBasis (gen z)))
  have hz := (tendsto_const_nhds (x := gen w)).inner (𝕜 := ℂ)
    (h.changeBasis.continuous.continuousAt.tendsto.comp (h.normal.act_limit z))
  refine tendsto_nhds_unique (hw.congr' (Eventually.of_forall fun n => ?_)) hz
  simp only [Function.comp_apply,map_sum,sum_inner,inner_sum,h.term_move]

theorem pull_gen (w : Modes) :
    (h.changeBasis.symm (gen w),h.changeBasis.symm (A.act w)) ∈ h.normal.graph := by
  rw [full_graph_iff]
  intro z
  rw [← h.changeBasis.inner_map_map (gen z),← h.changeBasis.inner_map_map (h.normal.act z),
    h.changeBasis.apply_symm_apply,h.changeBasis.apply_symm_apply]
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg conj (h.action_move w z)).trans (inner_conj_symm _ _))

theorem lift_graph (x y : Sector) (e : (x,y) ∈ h.normal.graph) :
    (h.changeBasis x,h.changeBasis y) ∈ A.graph := by
  rw [full_graph_iff]
  intro w
  rw [← h.changeBasis.symm.inner_map_map (gen w),← h.changeBasis.symm.inner_map_map (A.act w),
    h.changeBasis.symm_apply_apply,h.changeBasis.symm_apply_apply]
  exact h.normal.graph_sym (h.pull_gen w) e

theorem graph_iff (x y : Sector) :
    (h.changeBasis x,h.changeBasis y) ∈ A.graph ↔ (x,y) ∈ h.normal.graph := by
  refine ⟨fun e => (full_graph_iff _ _ _).mpr fun w => ?_,h.lift_graph x y⟩
  rw [← h.changeBasis.inner_map_map (gen w) y,← h.changeBasis.inner_map_map (h.normal.act w) x]
  exact A.graph_sym (h.lift_graph _ _ (h.normal.graph_gen w)) e

def physicalBasis : Op (↥fixed) where
  toFun x := ⟨h.changeBasis x.val,(h.preserves _).mpr x.property⟩
  invFun x := ⟨h.changeBasis.symm x.val,(h.preserves _).mp (by simp)⟩
  left_inv x := Subtype.ext (h.changeBasis.symm_apply_apply _)
  right_inv x := Subtype.ext (h.changeBasis.apply_symm_apply _)
  norm_map' x := h.changeBasis.norm_map x.val
  map_add' x y := Subtype.ext (map_add h.changeBasis x.val y.val)
  map_smul' c x := Subtype.ext (map_smul h.changeBasis c x.val)

theorem physicalBasis_apply (x : fixed) : (h.physicalBasis x).val = h.changeBasis x.val := rfl

theorem metric_diagonal (x y : fixed) :
    (h.physicalBasis x,h.physicalBasis y) ∈ A.metricMean.graph ↔
      (x,y) ∈ h.normal.metricMean.graph := by
  rw [A.metric_graph,h.normal.metric_graph,A.physical_graph,h.normal.physical_graph,
    A.mem_physicalGraph,h.normal.mem_physicalGraph]
  change (h.changeBasis x.val,period • h.changeBasis y.val) ∈ A.graph ↔
    (x.val,period • y.val) ∈ h.normal.graph
  rw [←map_smul,h.graph_iff]

#print axioms action_move
#print axioms graph_iff
#print axioms metric_diagonal
end Strict
end ADM.Gowdy.Operator.Spectrum
