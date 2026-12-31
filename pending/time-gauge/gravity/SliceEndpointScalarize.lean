import SliceEndpointPure
import SliceEndpointStateRows

/-! # Evaluate a local law in a state multiplicative only on the measured normal algebra -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
open Pair ContinuousMeter
variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Readout Ω E) (S : Set C(Ω,ℝ)) (p : Band Ω)
  {φ : Op E →L[ℝ] ℝ}


def Band.NormalReadings : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∃ X Y Z : C(Ω,ℝ), p.Rows t X Y Z ∧ X ∈ S

def asMean (h1 : φ 1 = 1)
    (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V) : Mean Ω where
  avg := φ.comp D.avg
  one := by rw [ContinuousLinearMap.comp_apply,D.one,h1]
  pos := fun f hf => hp _ (D.pos f hf)

theorem asMean_law (h1 : φ 1 = 1)
    (hp : ∀ V : Op E, (∀ x : E, 0 ≤ (⟪x,V x⟫_ℂ).re) → 0 ≤ φ V)
    (hm : ∀ U ∈ readAlgebra D S, ∀ V : Op E, φ (U*V) = φ U * φ V ∧ φ (V*U) = φ V * φ U)
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.Law (asMean D h1 hp).avg := by
  filter_upwards [hs,hl] with t ht hu
  obtain ⟨X,Y,Z,hX,he⟩ := hu
  obtain ⟨X',_,_,hX',hs'⟩ := ht
  have hx : X = X' := ContinuousMap.ext fun ξ => (hX.1 ξ).trans (hX'.1 ξ).symm
  have hmem : D.avg X ∈ readAlgebra D S := mem_readAlgebra D S (hx.symm ▸ hs')
  refine ⟨X,Y,Z,hX,?_⟩
  change φ (D.avg X) * φ (D.avg Y) = φ (D.avg Z)
  rw [← (hm _ hmem _).1,he]

theorem commute_in_readings
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    {U V : Op E} (hu : U ∈ readAlgebra D S) (hv : V ∈ readAlgebra D S) :
    Commute U V := by
  have hs := readAlgebra_self D S hc
  have hp := (hs _ ((readAlgebra D S).mul_mem hu hv)).star_eq
  rw [star_mul,(hs _ hu).star_eq,(hs _ hv).star_eq] at hp
  exact hp.symm
#print axioms asMean_law
#print axioms commute_in_readings

end Endpoint

end ADM.Slice
