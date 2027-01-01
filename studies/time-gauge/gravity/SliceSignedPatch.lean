import SliceSignedTilt

/-! # Signed classification of histories throughout the common open patch -/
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

def SameHistory (F : Ω → Frame) (ξ η : Ω) : Prop :=
  ∀ z ∈ Multi.common F, ((F ξ).g z.1,(F ξ).n z) = ((F η).g z.1,(F η).n z)

def SharpHistory (D : Readout Ω E) (F : Ω → Frame) : Prop :=
  ∀ f : C(Ω,ℝ), (∀ ξ η, SameHistory F ξ η → f ξ = f η) → f ∈ D.sharp

theorem SharpHistory.metric (hs : SharpHistory D F) : Endpoint.SharpMetric D F :=
  fun f hf => hs f fun ξ η he => hf ξ η fun z hz => (Prod.mk.inj (he z hz)).1

include H in
theorem SharpHistory.commute (hs : SharpHistory D F) : NormalCommute D F := by
  intro y hy w hw μ ν
  have h (z : Jet) (hz : z ∈ Multi.common F) (l : V →L[ℝ] ℝ) :
      N F l z ∈ D.sharp := by
    apply hs
    intro ξ η he
    rw [H.N_apply _ hz,H.N_apply _ hz,(Prod.mk.inj (he z hz)).2]
  exact sharp_commute (h y hy μ) (h w hw ν)

variable (o : ↥(Multi.common F) → Ω)

include H in
theorem patch_iff (hh : h ≠ 0) :
    (NormalCommute D F ∧ ∀ u : ↥(Multi.common F), TiltTests α u (o u)) ↔
    SharpHistory D F := by
  constructor
  · rintro ⟨hc,ht⟩ f hf
    apply D.sharp_iff_indistinguishable.mpr
    intro ξ η he
    apply hf
    intro y hy
    let u : ↥(Multi.common F) := ⟨y,hy⟩
    have hh' := (tilt_iff H hy (o u) α hc hh).mp (ht u)
    exact same_of_sixBands D H hy (o u) (bands_of_tests H hy (o u) hh') he
  · intro hs
    have hc := hs.commute H
    refine ⟨hc,fun u => (local_classification H u.property (o u) α hc hh).mpr ?_⟩
    exact fun f hf => hs f fun ξ η he => hf ξ η (he u u.property)

include H o in
theorem all_iff (hh : h ≠ 0) :
    (NormalCommute D F ∧
      ∀ Z ∈ Multi.common F, ∀ l μ u, (α l).test Z μ u = 0) ↔ SharpHistory D F := by
  constructor
  · rintro ⟨hc,ht⟩
    exact (patch_iff H α o hh).mp
      ⟨hc,fun u => tilt_of_all H u.property (o u) α ht⟩
  · intro hs
    refine ⟨hs.commute H,?_⟩
    intro y hy l μ v
    exact test_of_sharp H hy (o ⟨y,hy⟩) (α l)
      (fun f hf => hs f fun ξ η he => hf ξ η (he y hy)) μ v
#print axioms SharpHistory.metric
#print axioms SharpHistory.commute
#print axioms patch_iff
#print axioms all_iff

end Signed

end ADM.Slice
