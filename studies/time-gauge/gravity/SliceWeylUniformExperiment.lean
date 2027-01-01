import SliceWeylUniformDecision
import SliceWeylRange

/-! # Operational discrimination without an ancilla or an infinite input superposition. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 310000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

private theorem range_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (J : W →ₗᵢ[ℂ] W) (U : Pair.Op W) (S : Submodule ℂ W) :
    Convex ℝ {z : ℂ | ∃ v : ↥S, ‖v‖ = 1 ∧ ⟪J (U v.val),U (J v.val)⟫_ℂ = z} := by
  exact range_convex ((J.toLinearMap.comp U.toLinearMap).comp S.subtype)
    ((U.toLinearMap.comp J.toLinearMap).comp S.subtype)

theorem convex_comparisons (J : Space →ₗᵢ[ℂ] Space) (t : ℝ) :
    Convex ℝ (comparisons J t) :=
  range_comp J (flow t) finiteEnergy

/-- For every encoding and every positive-length time interval one experiment separates
the evolutions with a probability difference arbitrarily close to one. -/
theorem discrimination (J : Space →ₗᵢ[ℂ] Space) (hn : ∀ x, toAmbient (J x) ∈ neutral)
    {l r e : ℝ} (hl : l < r) (he : 0 < e) :
    ∃ t ∈ Icc l r, ∃ (v : Space) (B : ℝ), Reserve.supported (Reserve.band B) v ∧
      ‖v‖ = 1 ∧ ‖actual J hn t v‖ = 1 ∧ ‖intended J hn t v‖ = 1 ∧
      ∃ P : Pair.Op ↥neutral, IsStarProjection P ∧
        Branch.born P (intended J hn t v) = 1 ∧ Branch.born P (actual J hn t v) < e :=
  distinguish J hn (convex_comparisons J) hl he

#print axioms convex_comparisons
#print axioms discrimination

end Tidal.Fock.Thermal

end ADM.Slice
