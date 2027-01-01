import GowdyVolumeOperatorCore

/-! # Transport of signed momentum by a unitary change of coordinates

Both legs of the graph are moved by the same equivalence. Thus the
definition also applies when the target is only an admissible subspace
of the two-component Hilbert space.
-/
noncomputable section
namespace ADM.Gowdy.VolumeBlock
open History Filter Set MeasureTheory
open VolumeFlow VolumeTrace VolumeCurrent
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : Kin E ≃ₗᵢ[ℂ] H) {y z : H} {x w : Kin E}

private def pullback (T : LinearPMap ℂ (Kin E) (Kin E)) : Submodule ℂ (H × H) :=
  T.graph.comap (J.symm.toLinearEquiv.toLinearMap.prodMap J.symm.toLinearEquiv.toLinearMap)

private theorem pullback_graph (T : LinearPMap ℂ (Kin E) (Kin E)) :
    (pullback J T).toLinearPMap.graph = pullback J T := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨a,b⟩ h he
  change (J.symm a,J.symm b) ∈ T.graph at h
  change a = 0 at he
  subst a
  apply J.symm.injective
  rw [map_zero]
  exact T.graph_fst_eq_zero_snd h (map_zero J.symm)

/-- The self-adjoint realization in the target Hilbert space. -/
def transported : LinearPMap ℂ H H := (pullback J (VolumeOperator.K E)).toLinearPMap

/-- The initial restriction to transformed current packets. -/
def minimal : LinearPMap ℂ H H := (pullback J (VolumeOperator.coreK E)).toLinearPMap

/-- Transformed finite-band packets divisible by k. -/
def packets : Submodule ℂ H := core.comap J.symm.toLinearEquiv.toLinearMap

theorem graph_iff :
    (y,z) ∈ (transported J).graph ↔ TimesK (J.symm y) (J.symm z) := by
  rw [transported,pullback_graph]
  exact VolumeOperator.graph_iff

theorem mem_packets : y ∈ packets J ↔ J.symm y ∈ core := Iff.rfl

theorem minimal_iff :
    (y,z) ∈ (minimal J).graph ↔ y ∈ packets J ∧ (y,z) ∈ (transported J).graph := by
  rw [minimal,pullback_graph,mem_packets,graph_iff]
  exact VolumeOperator.core_graph_iff

theorem mapped_iff : (J x,J w) ∈ (transported J).graph ↔ TimesK x w := by
  rw [graph_iff,J.symm_apply_apply,J.symm_apply_apply]

theorem mapped_packets : J x ∈ packets J ↔ x ∈ core := by
  rw [mem_packets,J.symm_apply_apply]

theorem mapped_minimal_iff : (J x,J w) ∈ (minimal J).graph ↔ x ∈ core ∧ TimesK x w := by
  rw [minimal_iff,mapped_packets,mapped_iff]

theorem graph_exists :
    (y,z) ∈ (transported J).graph ↔ ∃ x w : Kin E, TimesK x w ∧ J x = y ∧ J w = z := by
  refine ⟨fun h => ⟨_,_,(graph_iff J).mp h,J.apply_symm_apply y,J.apply_symm_apply z⟩,?_⟩
  rintro ⟨x,w,h,rfl,rfl⟩
  exact (mapped_iff J).mpr h

theorem packet_exists :
    y ∈ packets J ↔ ∃ x : Kin E, x ∈ core ∧ J x = y := by
  refine ⟨fun h => ⟨_,(mem_packets J).mp h,J.apply_symm_apply y⟩,?_⟩
  rintro ⟨x,h,rfl⟩
  exact (mapped_packets J).mpr h

theorem domain_iff :
    y ∈ (transported J).domain ↔ J.symm y ∈ (VolumeOperator.K E).domain := by
  rw [LinearPMap.mem_domain_iff,VolumeOperator.domain_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,(graph_iff J).mp hz⟩
  rintro ⟨w,hw⟩
  refine ⟨J w,(graph_iff J).mpr ?_⟩
  rwa [J.symm_apply_apply]

theorem minimal_domain : (minimal J).domain = packets J := by
  ext y
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ((minimal_iff J).mp hz).1
  intro hy
  have h := (mem_packets J).mp hy
  rw [← VolumeOperator.core_domain] at h
  obtain ⟨w,hw⟩ := LinearPMap.mem_domain_iff.mp h
  refine ⟨J w,(minimal_iff J).mpr ⟨hy,(graph_iff J).mpr ?_⟩⟩
  rw [J.symm_apply_apply]
  exact (VolumeOperator.core_graph_iff.mp hw).2

theorem minimal_le : minimal J ≤ transported J := by
  apply LinearPMap.le_of_le_graph
  rintro ⟨y,z⟩ h
  exact ((minimal_iff J).mp h).2

#print axioms transported
#print axioms minimal
#print axioms packets
#print axioms graph_iff
#print axioms mem_packets
#print axioms minimal_iff
#print axioms mapped_iff
#print axioms mapped_packets
#print axioms mapped_minimal_iff
#print axioms graph_exists
#print axioms packet_exists
#print axioms domain_iff
#print axioms minimal_domain
#print axioms minimal_le

end ADM.Gowdy.VolumeBlock
