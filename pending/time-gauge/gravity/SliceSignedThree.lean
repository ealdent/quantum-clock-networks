import SliceSignedCover
import SliceSignedSharp

/-! # Three independent coordinate patches recover the marked geometry -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
open Cone ContinuousMeter Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Ω → Frame} {D : Readout Ω E} {z : Jet}
  (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω)

/-- The restrictions on different planes may use different commuting
algebras. No joint commutativity across the three planes is assumed. -/
def Tests (D : Readout Ω E) (H : SmoothFamily F) (hz : z ∈ Multi.common F) (ξ₀ : Ω) : Prop :=
  ∀ i j : Fin 3, ∀ h : i < j, ∃ S : Set C(Ω,ℝ),
    (∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g)) ∧
    (graph H hz ξ₀ (axes i j) (axes_inj h.ne)).OpLaw D S

theorem restrict_geometry (i : (ℝ × ℝ) →L[ℝ] Cov) (hi : Function.Injective i)
    {l : Cov} {v : ℝ × ℝ} (he : i v = l) (hl : l ≠ 0) :
    Restricts (graph H hz ξ₀ i hi) v (geometry H hz ξ₀ hl) := by
  refine ⟨fun _ => rfl,fun ξ => ?_,fun ξ => ?_⟩
  · rw [geometry_mid,graph_c,he]
  · rw [geometry_widthSq,graph_M,he]

theorem bands_of_tests (ht : Tests D H hz ξ₀) : SixBands D H hz ξ₀ := by
  intro i j _
  obtain ⟨k,l,hkl,v,hv⟩ := cover_ray i j
  obtain ⟨S,hc,hp⟩ := ht k l hkl
  exact (restrict_geometry H hz ξ₀ (axes k l) (axes_inj hkl.ne)
    hv (ray_ne i j)).sharp D S hp hc

theorem sharp_of_tests (ht : Tests D H hz ξ₀) :
    ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) =
      ((F η).g z.1,(F η).n z) → f ξ = f η) → f ∈ D.sharp :=
  (sixBands_iff D H hz ξ₀).mp (bands_of_tests H hz ξ₀ ht)

#print axioms restrict_geometry
#print axioms bands_of_tests
#print axioms sharp_of_tests

end Signed

end ADM.Slice
