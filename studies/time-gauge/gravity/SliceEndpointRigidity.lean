import SliceEndpointCubic
import SliceEndpointGeometry
import SliceContinuousAlgebraImage

/-! # Both directions of the single-band rigidity theorem -/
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


omit [CompactSpace Ω] in
theorem Band.equal_pair {ξ η : Ω} (hm : p.mid ξ = p.mid η)
    (hw : p.widthSq ξ = p.widthSq η) : p.a ξ = p.a η ∧ p.b ξ = p.b η := by
  have hh := (sq_eq_sq₀ (half_pos (sub_pos.mpr (p.gap ξ))).le
    (half_pos (sub_pos.mpr (p.gap η))).le).mp hw
  change (p.a ξ+p.b ξ)/2 = (p.a η+p.b η)/2 at hm
  constructor <;> linarith

theorem Band.sharp_of_law (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) (hl : p.Law D.avg) :
    p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp := by
  obtain ⟨hw,hm,hr⟩ := band_moments D S p hc hs hl
  refine ⟨hr, D.sharp_iff_indistinguishable.mpr ?_, D.sharp_iff_indistinguishable.mpr ?_⟩
  · exact fun _ _ he => (p.equal_pair (he _ hm) (he _ hw)).1
  · exact fun _ _ he => (p.equal_pair (he _ hm) (he _ hw)).2

theorem Band.law_of_sharp (hr : p.r ∈ D.sharp) (ha : p.a ∈ D.sharp) (hb : p.b ∈ D.sharp) :
    p.Law D.avg := by
  filter_upwards [p.row_exists,p.positive_near] with t ht hp
  obtain ⟨X,Y,Z,hX⟩ := ht
  have hs : X ∈ D.sharp := by
    apply D.sharp_iff_indistinguishable.mpr
    intro ξ η he
    rw [hX.1,hX.1,he _ hr,he _ ha,he _ hb]
  exact ⟨X,Y,Z,hX,((D.mem_sharp.mp hs Y).symm.trans (congrArg D.avg (Band.rows_mul hX hp)))⟩

theorem Band.law_iff (hc : ∀ f ∈ S, ∀ g ∈ S, Commute (D.avg f) (D.avg g))
    (hs : p.NormalReadings S) :
    p.Law D.avg ↔ p.r ∈ D.sharp ∧ p.a ∈ D.sharp ∧ p.b ∈ D.sharp :=
  ⟨p.sharp_of_law D S hc hs, fun h => p.law_of_sharp D h.1 h.2.1 h.2.2⟩
#print axioms Band.equal_pair
#print axioms Band.sharp_of_law
#print axioms Band.law_of_sharp
#print axioms Band.law_iff

end Endpoint

end ADM.Slice
