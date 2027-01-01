import GowdyVolumeOperatorResolvent

/-! # Self-adjointness from the two imaginary translates

An arbitrary element of the adjoint graph is compared with the exact
solution of the positive translate. Surjectivity of the other translate
then tests the discrepancy against every vector of the Hilbert space.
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

theorem test_iff : TimesK x w ↔
    ∀ u v : Kin E, TimesK u v → ⟪v,x⟫_ℂ = ⟪u,w⟫_ℂ := by
  refine ⟨fun h _ _ h' => symmetric h' h,fun h => ?_⟩
  obtain ⟨p,q,hp,he⟩ := onto_plus (w + Complex.I • x)
  have hpx : p = x := by
    apply ext_inner_left ℂ
    intro y
    obtain ⟨u,v,hu,hy⟩ := onto_minus y
    have ht := congrArg (fun z : Kin E => ⟪u,z⟫_ℂ) he
    dsimp only at ht
    rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right] at ht
    rw [← hy,inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,
      Complex.conj_I,neg_mul,neg_mul,sub_neg_eq_add,sub_neg_eq_add,symmetric hu hp,h u v hu]
    exact ht
  subst p
  have hqw : q = w := add_right_cancel he
  exact hqw ▸ hp

variable [CompleteSpace E]

theorem adjoint_test {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (T : LinearPMap ℂ X X) (h : Dense (T.domain : Set X)) {u v : X} :
    (u,v) ∈ T.adjoint.graph ↔ ∀ a b : X, (a,b) ∈ T.graph → ⟪b,u⟫_ℂ = ⟪a,v⟫_ℂ := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint h,Submodule.mem_adjoint_iff]
  simp only [sub_eq_zero]

theorem adjoint_graph_iff : (x,w) ∈ (K E).adjoint.graph ↔ TimesK x w := by
  rw [adjoint_test (K E) (dense_domain (E := E)),test_iff]
  simp only [graph_iff]

theorem selfAdjoint (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    IsSelfAdjoint (K E) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x,w⟩
  exact adjoint_graph_iff.trans graph_iff.symm

theorem closed : IsClosed ((K E).graph : Set (Kin E × Kin E)) :=
  (selfAdjoint E).isClosed

#print axioms test_iff
#print axioms adjoint_test
#print axioms adjoint_graph_iff
#print axioms selfAdjoint
#print axioms closed

end ADM.Gowdy.VolumeOperator
