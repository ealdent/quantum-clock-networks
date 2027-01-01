import GowdySpectrumEntry

/-!
# Essential self-adjointness of the actual observable

The regularization works before taking the constraint. Group averaging
then identifies the entire physical graph by the projected coherent
tests. Thus the original closed operator is already self-adjoint.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Regular

theorem full_graph_iff (A : Prescription) (x y : Sector) :
    (x,y) ∈ A.graph ↔ ∀ w, ⟪gen w,y⟫_ℂ = ⟪A.act w,x⟫_ℂ := by
  refine ⟨fun h => A.graph_test h,fun h => ?_⟩
  have e := LinearPMap.isSelfAdjoint_def.mp (full_selfAdjoint A)
  rw [← A.full_graph,←e,LinearPMap.adjoint_graph_eq_graph_adjoint A.full_dense,
    Submodule.mem_adjoint_iff]
  intro p q hp
  rw [A.full_graph] at hp
  change ⟪q,x⟫_ℂ - ⟪p,y⟫_ℂ = 0
  apply sub_eq_zero.mpr
  refine A.graph_induction (P := fun z => ⟪z.2,x⟫_ℂ = ⟪z.1,y⟫_ℂ)
    hp (isClosed_eq (by fun_prop) (by fun_prop)) (fun w => (h w).symm) (by simp)
    (fun a b ha hb => ?_) (fun c a ha => ?_)
  · simp only [Prod.snd_add,Prod.fst_add,inner_add_left,ha,hb]
  · change ⟪c • a.2,x⟫_ℂ = ⟪c • a.1,y⟫_ℂ
    simp only [inner_smul_left,ha]

theorem physical_graph_iff (A : Prescription) (x y : fixed) :
    (x,y) ∈ A.physical.graph ↔ ∀ w, ⟪avgMap (gen w),y⟫_ℂ = ⟪avgMap (A.act w),x⟫_ℂ := by
  rw [A.physical_graph,A.mem_physicalGraph,full_graph_iff]
  simp only [avg_left,mul_right_inj' period_ne]

theorem physical_selfAdjoint (A : Prescription) : IsSelfAdjoint A.physical := by
  have hs : A.physical.IsFormalAdjoint A.physical := fun x y => (A.physical_symmetric x y).symm
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hs.le_adjoint A.physical_dense)
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,y⟩ h
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint A.physical_dense,Submodule.mem_adjoint_iff] at h
  rw [physical_graph_iff]
  exact fun w => (sub_eq_zero.mp (h _ _ (A.projected_gen w))).symm

theorem metric_graph_iff (A : Prescription) (x y : fixed) :
    (x,y) ∈ A.metricMean.graph ↔
    ∀ w, ⟪avgMap (gen w),y⟫_ℂ = ⟪period⁻¹ • avgMap (A.act w),x⟫_ℂ := by
  rw [A.metric_graph,physical_graph_iff]
  apply forall_congr'
  intro w
  change ⟪_,period • y⟫_ℂ = ⟪_,x⟫_ℂ ↔ _
  rw [inner_smul_right,inner_smul_left,period_conj]
  constructor
  · intro h
    rw [←h,inv_mul_cancel_left₀ period_ne]
  · intro h
    rw [h,mul_inv_cancel_left₀ period_ne]

theorem metric_gen (A : Prescription) (w : Modes) :
    (avgMap (gen w),period⁻¹ • avgMap (A.act w)) ∈ A.metricMean.graph := by
  rw [A.metric_graph]
  change (_,period • (period⁻¹ • avgMap (A.act w))) ∈ _
  rw [smul_inv_smul₀ period_ne]
  exact A.projected_gen w

theorem metric_selfAdjoint (A : Prescription) : IsSelfAdjoint A.metricMean := by
  have hs : A.metricMean.IsFormalAdjoint A.metricMean := fun x y => (A.metric_symmetric x y).symm
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hs.le_adjoint A.metric_dense)
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,y⟩ h
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint A.metric_dense,Submodule.mem_adjoint_iff] at h
  rw [metric_graph_iff]
  exact fun w => (sub_eq_zero.mp (h _ _ (metric_gen A w))).symm

theorem accumulated_selfAdjoint {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    IsSelfAdjoint (accumulated hs ha ht).metricMean := metric_selfAdjoint _

#print axioms full_graph_iff
#print axioms physical_selfAdjoint
#print axioms metric_graph_iff
#print axioms metric_selfAdjoint
#print axioms accumulated_selfAdjoint
end ADM.Gowdy.Operator.Spectrum
