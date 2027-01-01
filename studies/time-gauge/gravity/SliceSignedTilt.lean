import SliceSignedClassification
import SliceEndpointTwoSite

/-! # Three families of one-site brackets with unrestricted normal signs -/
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
open Endpoint (normalFamily NormalCommute)
variable {h : ℝ} {B : Surface → Op E} {𝒟 : Submodule ℂ (Surface → E)}
    {K : Module.End ℂ ↥𝒟} {P Q : Cov → Module.End ℂ ↥𝒟}
    (α : ∀ l, Acts F D l h B 𝒟 K (P l) (Q l))

def TiltTests (z : Jet) (ξ₀ : Ω) : Prop :=
  ∀ i j : Fin 3, i < j → ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ v w u,
    (α (axes i j w)).test (slant z ((F ξ₀).n z) (axes i j x) 1)
      ((axes i j v).comp (pull (F ξ₀) z)) u = 0

theorem tilt_iff (hc : NormalCommute D F) (hh : h ≠ 0) :
    TiltTests α z ξ₀ ↔ Tests D H hz ξ₀ := by
  constructor
  · intro h i j hij
    refine ⟨normalFamily F,hc.on_family,?_⟩
    filter_upwards [h i j hij,graph_rows H hz ξ₀ (axes i j) (axes_inj hij.ne)] with x ht g
    refine ⟨g.normal,?_⟩
    exact fun v w Y W hY hW => (g.vanish_iff H hz (α _) hh hY hW).mp (ht v w)
  · intro h i j hij
    obtain ⟨S,_,hs⟩ := h i j hij
    filter_upwards [hs,graph_rows H hz ξ₀ (axes i j) (axes_inj hij.ne)] with x ht g v w
    obtain ⟨Y,W,hY,hW⟩ := g.exists_rows H v w
    exact (g.vanish_iff H hz (α _) hh hY hW).mpr (ht.2 _ _ _ _ hY hW)

include H hz in
theorem local_classification (hc : NormalCommute D F) (hh : h ≠ 0) :
    TiltTests α z ξ₀ ↔ ∀ f : C(Ω,ℝ), (∀ ξ η, ((F ξ).g z.1,(F ξ).n z) =
      ((F η).g z.1,(F η).n z) → f ξ = f η) → f ∈ D.sharp :=
  (tilt_iff H hz ξ₀ α hc hh).trans (tests_iff H hz ξ₀)

include H hz in
theorem tilt_of_all (ht : ∀ Z ∈ Multi.common F, ∀ l μ u, (α l).test Z μ u = 0) :
    TiltTests α z ξ₀ := by
  intro i j hij
  filter_upwards [graph_rows H hz ξ₀ (axes i j) (axes_inj hij.ne)] with x g v w u
  exact ht _ g.patch _ _ u
#print axioms tilt_iff
#print axioms local_classification
#print axioms tilt_of_all

end Signed

end ADM.Slice
