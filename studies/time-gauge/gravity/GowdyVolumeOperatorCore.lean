import GowdyVolumeOperatorTrim
import GowdyVolumeOperatorAdjoint

/-! # A graph core and a uniqueness test for the volume generator

The maximal graph is both the closure and the adjoint graph of the
restriction. Testing against the same packets as in the current formula
therefore suffices to determine the full unbounded operator.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x y z w : Kin E}

theorem core_test_iff : TimesK x w ↔
    ∀ u v : Kin E, u ∈ core → TimesK u v → ⟪v,x⟫_ℂ = ⟪u,w⟫_ℂ := by
  refine ⟨fun h _ _ _ h' => symmetric h' h,fun h => test_iff.mpr ?_⟩
  intro u v hv
  have hl := (trim_tendsto v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := x))
  have hr := (trim_tendsto u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := w))
  exact tendsto_nhds_unique (hl.congr fun n => h _ _ (trim_core n u) (trim_times n hv)) hr

variable [CompleteSpace E]

theorem core_graph_closure : (coreK E).graph.topologicalClosure = (K E).graph := by
  apply le_antisymm
  · exact closure_minimal (LinearPMap.le_graph_of_le (core_le (E := E))) (closed (E := E))
  rintro ⟨x,w⟩ hw
  obtain ⟨ha,ht⟩ := core_approx (graph_iff.mp hw)
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n =>
    core_graph_iff.mpr ⟨(ha n).1,(ha n).2.2⟩)

theorem core_closure : (coreK E).closure = K E := by
  have h : (coreK E).IsClosable := ⟨K E,core_graph_closure⟩
  apply LinearPMap.eq_of_eq_graph
  exact h.graph_closure_eq_closure_graph.symm.trans core_graph_closure

theorem hasCore : (K E).HasCore core := by
  have h := LinearPMap.closureHasCore (coreK E)
  rw [core_domain,core_closure] at h
  exact h

theorem core_adjoint : (coreK E).adjoint = K E := by
  have hd : Dense ((coreK E).domain : Set (Kin E)) := by
    rw [core_domain]
    exact core_dense
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x,w⟩
  rw [adjoint_test (coreK E) hd,graph_iff,core_test_iff]
  simp only [core_graph_iff,and_imp]

#print axioms core_test_iff
#print axioms core_graph_closure
#print axioms core_closure
#print axioms hasCore
#print axioms core_adjoint

end ADM.Gowdy.VolumeOperator
