import SliceEndpointStateCharacter

/-! # Scalarization of an arbitrary commuting set of readout values -/
noncomputable section
namespace ADM.Slice.Endpoint
open Pair ContinuousMeter Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    (D : Readout Ω E) (S : Set C(Ω,ℝ))

/-- Closed real unital algebra of a chosen family of readings. -/
def readAlgebra : Subalgebra ℝ (Op E) :=
  (Algebra.adjoin ℝ (D.avg '' S)).topologicalClosure

theorem mem_readAlgebra {f : C(Ω,ℝ)} (hf : f ∈ S) :
    D.avg f ∈ readAlgebra D S :=
  subset_closure (Algebra.subset_adjoin (show D.avg f ∈ D.avg '' S from ⟨f,hf,rfl⟩))

theorem readAlgebra_self (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g)) :
    ∀ U ∈ readAlgebra D S, IsSelfAdjoint U := by
  have hm : ∀ A ∈ D.avg '' S, ∀ B ∈ D.avg '' S, Commute A B := by
    rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    exact hc _ hf _ hg
  have ha : ∀ U ∈ Algebra.adjoin ℝ (D.avg '' S), IsSelfAdjoint U := by
    intro U hu
    induction hu using Algebra.adjoin_induction with
    | mem A ha =>
      obtain ⟨f,_,rfl⟩ := ha
      exact D.self _
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact (show IsSelfAdjoint r from star_trivial r).smul (IsSelfAdjoint.one _)
    | add A B _ _ hA hB => exact hA.add hB
    | mul A B ha hb hA hB =>
      have hcomm : Commute B A :=
        Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun W hw =>
          (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb (hm _ hw)).symm
      rw [isSelfAdjoint_iff,star_mul,hA.star_eq,hB.star_eq,hcomm.eq]
  have hcl : IsClosed {U : Op E | IsSelfAdjoint U} :=
    isClosed_eq continuous_star continuous_id
  exact fun _ h => closure_minimal (fun U hU => ha _ hU) hcl h

theorem read_character (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    {T : Op E} (ht : T ∈ readAlgebra D S) (hne : T ≠ 0) :
    ∃ φ : Op E →L[ℝ] ℝ, φ 1 = 1 ∧ |φ T| = ‖T‖ ∧
      (∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V) ∧
      ∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U :=
  norming _ (readAlgebra_self D S hc) ht hne

#print axioms mem_readAlgebra
#print axioms readAlgebra_self
#print axioms read_character
end ADM.Slice.Endpoint
