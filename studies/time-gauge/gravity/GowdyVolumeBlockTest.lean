import GowdyVolumeBlockBase

/-! # Identification by tests against the transformed packet graph

The order of the arguments in the test is suited to integration by parts.
It is equivalent to the full maximal graph condition without any prior
regularity hypothesis on the candidate data pair.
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

theorem symmetric {p q : H}
    (h : (p,q) ∈ (transported J).graph) (h' : (y,z) ∈ (transported J).graph) :
    ⟪q,y⟫_ℂ = ⟪p,z⟫_ℂ := by
  have he := VolumeOperator.symmetric ((graph_iff J).mp h) ((graph_iff J).mp h')
  simpa only [J.symm.inner_map_map] using he

theorem test_left_iff : (y,z) ∈ (transported J).graph ↔
    ∀ v w : Kin E, v ∈ core → TimesK v w → ⟪J w,y⟫_ℂ = ⟪J v,z⟫_ℂ := by
  obtain ⟨x,rfl⟩ := J.surjective y
  obtain ⟨u,rfl⟩ := J.surjective z
  rw [mapped_iff,VolumeOperator.core_test_iff]
  simp only [J.inner_map_map]

theorem test_iff : (y,z) ∈ (transported J).graph ↔
    ∀ v w : Kin E, v ∈ core → TimesK v w → ⟪y,J w⟫_ℂ = ⟪z,J v⟫_ℂ := by
  rw [test_left_iff]
  constructor <;> intro h v w hv hw <;>
    simpa only [inner_conj_symm] using congrArg conj (h v w hv hw)

theorem test_band_iff : (y,z) ∈ (transported J).graph ↔
    ∀ (p v w : Kin E) (R : ℝ), 0 ≤ R → TimesK p v → TimesK v w →
      Band R p → Band R v → ⟪y,J w⟫_ℂ = ⟪z,J v⟫_ℂ := by
  rw [test_iff]
  constructor
  · exact fun h p v w R hr hp hv hb hc => h v w ⟨p,hp,R,hr,hc,hb⟩ hv
  rintro h v w ⟨p,hp,R,hr,hc,hb⟩ hv
  exact h p v w R hr hp hv hb hc

theorem packet_dense : Dense (packets J : Set H) := by
  intro y
  obtain ⟨x,rfl⟩ := J.surjective y
  apply mem_closure_of_tendsto ((J.continuous.tendsto x).comp (VolumeOperator.trim_tendsto x))
  exact Eventually.of_forall fun n => (mapped_packets J).mpr (VolumeOperator.trim_core n x)

theorem minimal_dense : Dense ((minimal J).domain : Set H) := by
  rw [minimal_domain]
  exact packet_dense J

theorem dense_domain : Dense ((transported J).domain : Set H) :=
  (minimal_dense J).mono (minimal_le J).1

variable [CompleteSpace H]

theorem adjoint_eq (T : LinearPMap ℂ H H) (hl : minimal J ≤ T) (hu : T ≤ transported J) :
    T.adjoint = transported J := by
  have hd : Dense (T.domain : Set H) := (minimal_dense J).mono hl.1
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨y,z⟩
  rw [VolumeOperator.adjoint_test T hd]
  constructor
  · intro h
    apply (test_left_iff J).mpr
    exact fun v w hv hw => h (J v) (J w) (LinearPMap.le_graph_of_le hl
      ((mapped_minimal_iff J).mpr ⟨hv,hw⟩))
  exact fun h _ _ hp => symmetric J (LinearPMap.le_graph_of_le hu hp) h

theorem minimal_adjoint : (minimal J).adjoint = transported J :=
  adjoint_eq J (minimal J) le_rfl (minimal_le J)

theorem selfAdjoint : IsSelfAdjoint (transported J) :=
  LinearPMap.isSelfAdjoint_def.mpr (adjoint_eq J (transported J) (minimal_le J) le_rfl)

theorem closed : IsClosed ((transported J).graph : Set (H × H)) :=
  (selfAdjoint J).isClosed

#print axioms symmetric
#print axioms test_left_iff
#print axioms test_iff
#print axioms test_band_iff
#print axioms packet_dense
#print axioms minimal_dense
#print axioms dense_domain
#print axioms adjoint_eq
#print axioms minimal_adjoint
#print axioms selfAdjoint
#print axioms closed

end ADM.Gowdy.VolumeBlock
