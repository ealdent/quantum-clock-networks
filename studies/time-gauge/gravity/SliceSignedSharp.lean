import SliceSignedReadLaw

/-! # Two tilt directions force sharpness with either orientation -/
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
variable {p : Plane Ω} {b : Band Ω} {v : ℝ × ℝ}
open Pair ContinuousMeter
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (D : Readout Ω E) (S : Set C(Ω,ℝ))

/-- A measured conormal may reverse orientation across sharp sectors.
Only orientations in the support of a single character must agree. -/
theorem Restricts.sharp (h : Restricts p v b) (hl : p.OpLaw D S)
    (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g)) :
    b.r ∈ D.sharp ∧ b.a ∈ D.sharp ∧ b.b ∈ D.sharp := by
  obtain ⟨hn,hb⟩ := h.read D S hl
  apply b.sharp_of_law D S hc hn hb
  apply b.pureOn_of_coOriented D S hn
  intro φ h1 hp hm _
  obtain ⟨σ,hσ,hp'⟩ := p.orientation (Endpoint.asMean D h1 hp)
    (Plane.scalar D S hl h1 hp hm)
  intro ξ hξ η hη
  rw [h.rate,h.rate]
  have hs := mul_pos (hp' ξ hξ) (hp' η hη)
  rcases hσ with rfl | rfl <;> simpa using hs
#print axioms Restricts.sharp

end Signed

end ADM.Slice
