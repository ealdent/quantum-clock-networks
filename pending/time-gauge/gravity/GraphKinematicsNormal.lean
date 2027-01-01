import GraphKinematicsExtension
import GraphKinematicsWeights

/-! # Every real scalar potential has a self-adjoint realization on the full space -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

section
variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Positions
variable (s : Positions D E) {q : Tensor D} (W : s.Potential) {T : s.Operator}

theorem potential_real : s.NoPhase W := by
  have h (a b : D) : ⟪W.V a,s.J b⟫_ℂ = ⟪W.V 1,s.J (star a*b)⟫_ℂ := by
    simpa only [mul_one] using W.mul a 1 b
  intro a b ha hb
  rw [inner_conj_symm,← W.sym,h b a,h a b,ha,hb,mul_comm a b]

theorem extend [CompleteSpace E] [StarModule ℂ D] (h : s.Develops q W T) :
    ∃ A : LinearPMap ℂ E E, IsSelfAdjoint A ∧
      s.closedGraph T ⊆ A.graph ∧ ∀ a, (s.J a,T (s.insertion a)) ∈ A.graph := by
  obtain ⟨A,hA,hg⟩ := s.self_adjoint h (s.potential_real W)
  exact ⟨A,hA,hg,fun a => hg (subset_closure ⟨s.insertion a,rfl⟩)⟩
end Positions
end

open MeasureTheory MovingGauge
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {γ : Measure E} [IsProbabilityMeasure γ] {j : H →L[ℝ] E}
    {J B C X : ℝ}
open TorusSpace LapseShell LapseShell.Torus LapseShell.Torus.Face
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {D Ω Z X₀ : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [MeasurableSpace Ω] {μ : Measure Ω} {s : Positions D (Lp ℂ 2 μ)}

namespace Charted
variable {k : Kinetic D Z X₀} (p : Charted s k γ j J)

/-- Simultaneous existence of self-adjoint extensions on the original
physical Hilbert space. Their common restrictions on the algebra are
specified. Covariance on larger domains requires a compatible choice. -/
theorem self_adjoint [StarModule ℂ D] :
    ∃ A : R → LinearPMap ℂ (Lp ℂ 2 μ) (Lp ℂ 2 μ),
      ∀ N, IsSelfAdjoint (A N) ∧ s.closedGraph (p.normal N) ⊆ (A N).graph ∧
        ∀ a, (s.J a,p.normal N (s.insertion a)) ∈ (A N).graph := by
  choose A hA using fun N => s.extend (p.W N) (p.develops N)
  exact ⟨A,hA⟩

end Charted
#print axioms Positions.potential_real
#print axioms Positions.extend
#print axioms Charted.self_adjoint
end ADM.GraphKinematics
