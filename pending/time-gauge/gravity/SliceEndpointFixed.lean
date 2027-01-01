import SliceEndpointEdge
import SliceEndpointReparam

/-! # A scalar law fixes both endpoints without restrictions on their signs -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


theorem Mean.upper_fixed (hl : p.Law m.avg) {ξ η : Ω} (hξ : ξ ∈ m.support)
    (hη : η ∈ m.support) : p.a ξ = p.a η := by
  obtain ⟨L,hL⟩ := p.positive_shift
  obtain ⟨ζ,hζ,hx⟩ := m.maximizer (p.shift L).a
  have he {ι} (hi : ι ∈ m.support) := m.edge (p.shift L) hL (p.shift_law m hl L) hζ hx hi
  have ht := (he hξ).trans (he hη).symm
  exact add_right_cancel (show p.a ξ + L = p.a η + L from ht)

theorem Mean.endpoints (hl : p.Law m.avg) {ξ η : Ω} (hξ : ξ ∈ m.support)
    (hη : η ∈ m.support) : p.a ξ = p.a η ∧ p.b ξ = p.b η := by
  refine ⟨m.upper_fixed p hl hξ hη,?_⟩
  have he := m.upper_fixed p.reflect (p.reflect_law m hl) hξ hη
  exact neg_injective (show -p.b ξ = -p.b η from he)

theorem Mean.eval (f : C(Ω,ℝ)) {ξ : Ω} (hh : ∀ η ∈ m.support, f η = f ξ) :
    m.avg f = f ξ := by
  rw [← m.const (f ξ)]
  exact m.congr hh
#print axioms Mean.upper_fixed
#print axioms Mean.endpoints
#print axioms Mean.eval

end Endpoint

end ADM.Slice
