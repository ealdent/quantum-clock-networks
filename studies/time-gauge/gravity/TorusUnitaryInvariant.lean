import TorusUnitarySplit

/-! # Preservation of closed particle or gauge sectors. -/
noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Path
attribute [local instance] realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {A : Path E}

theorem evolve_mem {V : Submodule ℂ E} [CompleteSpace V]
    (h : ∀ t x, x ∈ V → A.H t x ∈ V) (κ s t : ℝ) {x : E} (hx : x ∈ V) :
    A.evolve κ s t x ∈ V := by
  have hc (r : ℝ) : Commute (A.H r) V.starProjection := by
    refine ContinuousLinearMap.ext (fun y => Eq.symm ?_)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact h _ _ (V.starProjection_apply_mem y)
    intro z hz
    change ⟪A.H r y - A.H r (V.starProjection y), z⟫_ℂ = 0
    rw [← map_sub]
    refine (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A.hermitian r) (y - V.starProjection y) z).trans ?_
    exact Submodule.starProjection_inner_eq_zero _ _ (h r z hz)
  have he := pass_evolve hc κ s t x
  rw [Submodule.starProjection_eq_self_iff.mpr hx] at he
  exact Submodule.starProjection_eq_self_iff.mp he.symm
#print axioms evolve_mem

end Path

end ADM.Quantum.TorusUnitary
