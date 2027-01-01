import GraphKinematicsCayley
import GraphKinematicsSpatial

/-! # Self-adjoint realizations for each prescribed lapse
The completion of a Cayley isometry is a choice. No assertion of
essential self-adjointness or of a common extension domain is made. -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
open ParityCayley
variable (s : Positions D E) {q : Tensor D} {W : s.Potential} {T : s.Operator}

private theorem inverse [CompleteSpace E] (U : E ≃ₗᵢ[ℂ] E)
    (hc : ∀ a, U (s.before T a) = s.after T a) :
    ∃ A : LinearPMap ℂ E E, IsSelfAdjoint A ∧ s.closedGraph T ⊆ A.graph := by
  let A := (inverseGraph U).toLinearPMap
  have hu (a : D) : Matches U 1 (s.J a) (T (s.insertion a)) := by
    rw [Matches,z_one]
    exact hc a
  have hg : A.graph = inverseGraph U := by
    apply Submodule.toLinearPMap_graph_eq
    rintro ⟨x,y⟩ (hx : Matches U 1 x y) (hz : x=0)
    subst x
    apply s.toTests.ext
    intro a
    rw [hx.symmetry (hu a) one_ne_zero,inner_zero_left,inner_zero_left]
  have eq (x y : E) : (x,y) ∈ A.graph ↔ Matches U 1 x y := by
    rw [hg]
    rfl
  have hd : Dense (A.domain : Set E) := by
    apply Dense.mono _ (show Dense (Set.range s.J) from s.total)
    rintro _ ⟨a,rfl⟩
    obtain ⟨v,hv,-⟩ := A.mem_graph_iff.mp ((eq _ _).mpr (hu a))
    change v.val = s.J a at hv
    rw [←hv]
    exact v.property
  have ht : A.IsFormalAdjoint A := by
    intro x y
    have hv (v : A.domain) := (eq v.val (A v)).mp (A.mem_graph_iff.mpr ⟨v,rfl,rfl⟩)
    exact (hv x).symmetry (hv y) one_ne_zero
  refine ⟨A,?_,?_⟩
  · rw [LinearPMap.isSelfAdjoint_def]
    refine le_antisymm (LinearPMap.le_of_le_graph ?_) (ht.le_adjoint hd)
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd]
    rintro ⟨x,y⟩ hxy
    apply (eq x y).mpr
    unfold Matches
    apply ext_inner_left ℂ
    intro w
    obtain ⟨v,rfl⟩ := U.surjective w
    obtain ⟨a,b,hm,h₁,h₂⟩ := decompose U one_ne_zero v
    have hd' : ⟪b,x⟫_ℂ = ⟪a,y⟫_ℂ :=
      sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp hxy a b ((eq a b).mpr hm))
    rw [U.inner_map_map,←h₂,←h₁]
    exact inner_eq 1 hd'
  · rw [hg]
    have hclosed : IsClosed (inverseGraph U : Set (E × E)) := by
      exact isClosed_eq (U.continuous.comp
        (continuous_fst.sub (continuous_snd.const_smul (z 1))))
        (continuous_fst.add (continuous_snd.const_smul (z 1)))
    apply closure_minimal _ hclosed
    rintro _ ⟨⟨_,a,rfl⟩,rfl⟩
    exact hu a

theorem self_adjoint [CompleteSpace E] [StarModule ℂ D] (h : s.Develops q W T)
    (hv : s.NoPhase W) :
    ∃ A : LinearPMap ℂ E E, IsSelfAdjoint A ∧ s.closedGraph T ⊆ A.graph := by
  obtain ⟨U,hU⟩ := s.Cayley_unitary h hv
  exact s.inverse U hU

end Positions
#print axioms Positions.self_adjoint
end ADM.GraphKinematics
